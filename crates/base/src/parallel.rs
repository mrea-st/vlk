use std::sync::OnceLock;

use rayon::{ThreadPool, ThreadPoolBuilder};

/// Statements and expressions are walked by recursion.
pub const STACK_BYTES: usize = 64 << 20;

/// The most threads `VLK_THREADS` allows, or what is wrong with its value.
pub fn limit() -> Result<Option<std::num::NonZeroUsize>, String> {
    std::env::var_os("VLK_THREADS")
        .map(|value| {
            value
                .to_str()
                .and_then(|text| text.parse().ok())
                .ok_or_else(|| format!("VLK_THREADS is {value:?}, not a number from 1 up"))
        })
        .transpose()
}

pub fn pool() -> Option<&'static ThreadPool> {
    static POOL: OnceLock<Option<ThreadPool>> = OnceLock::new();
    POOL.get_or_init(|| {
        crate::timing::scope!("parallel::pool");
        let cores = std::thread::available_parallelism().map_or(1, std::num::NonZero::get);
        let threads = limit()
            .ok()
            .flatten()
            .map_or(cores, |limit| limit.get().min(cores));
        // One thread does the work itself: a pool would only add a thread that waits.
        if threads == 1 {
            return None;
        }
        ThreadPoolBuilder::new()
            .num_threads(threads)
            .stack_size(STACK_BYTES)
            .build()
            .ok()
    })
    .as_ref()
}

pub fn threads() -> usize {
    pool().map_or(1, ThreadPool::current_num_threads)
}

pub fn map<T: Sync, R: Send>(items: &[T], work: impl Fn(&T) -> R + Sync + Send) -> Vec<R> {
    use rayon::iter::{IndexedParallelIterator, IntoParallelRefIterator, ParallelIterator};

    if items.len() <= 1 {
        return items.iter().map(work).collect();
    }
    match pool() {
        Some(pool) => pool.install(|| items.par_iter().with_max_len(1).map(work).collect()),
        None => items.iter().map(work).collect(),
    }
}
