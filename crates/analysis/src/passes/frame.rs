mod saves;
mod stores;

pub use saves::elide_callee_saves;
pub use stores::drop_dead_frame_stores;
pub(crate) use stores::may_store_to_frame;

#[cfg(test)]
mod tests;
