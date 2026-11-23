use std::{
    fs::{File, OpenOptions},
    path::Path,
};

// TODO: move this to some utils crate.

pub(crate) struct FileLock {
    file: File,
}

impl FileLock {
    pub(crate) fn new(file_path: &Path, lock_name: &str) -> std::io::Result<Self> {
        std::fs::create_dir_all(file_path.parent().expect("can't create lock on filesystem root"))?;
        let file = OpenOptions::new().create(true).truncate(false).write(true).open(file_path)?;
        // Block only when the non-blocking attempt failed. A successful
        // `try_lock_exclusive` already holds the lock, and Windows file locks
        // are not reentrant: locking the same range again through the same
        // handle waits for ever (every `nargo check` hung in
        // `lock_git_deps` on Windows).
        if fs2::FileExt::try_lock_exclusive(&file).is_err() {
            eprintln!("Waiting for lock on {lock_name}...");
            fs2::FileExt::lock_exclusive(&file)?;
        }

        Ok(Self { file })
    }
}

impl Drop for FileLock {
    fn drop(&mut self) {
        if let Err(e) = fs2::FileExt::unlock(&self.file) {
            tracing::warn!("failed to release lock: {e:?}");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::FileLock;
    use std::{sync::mpsc, thread, time::Duration};

    /// Taking an uncontended lock returns at once, and it can be taken again
    /// once released. On Windows this hung before the lock was taken only once.
    #[test]
    fn an_uncontended_lock_is_taken_without_waiting() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(".package-cache");
        let (tx, rx) = mpsc::channel();
        let p = path.clone();
        thread::spawn(move || {
            drop(FileLock::new(&p, "test").unwrap());
            let second = FileLock::new(&p, "test").unwrap();
            tx.send(()).unwrap();
            drop(second);
        });
        rx.recv_timeout(Duration::from_secs(30))
            .expect("FileLock::new blocked on an uncontended lock");
    }
}
