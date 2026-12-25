mod saves;
mod stores;

pub use saves::elide_callee_saves;
pub use stores::drop_dead_frame_stores;

#[cfg(test)]
mod tests;
