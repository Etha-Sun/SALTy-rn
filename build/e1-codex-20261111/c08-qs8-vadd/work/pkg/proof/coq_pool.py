"""One 32-slot Coq pool shared by this package's concurrent runners."""
from contextlib import contextmanager
from pathlib import Path
import fcntl
import time
POOL=Path(__file__).resolve().parents[2]/'runs/.coq-pool'
@contextmanager
def slot():
    POOL.mkdir(parents=True,exist_ok=True)
    selected=None
    while selected is None:
        for i in range(32):
            f=(POOL/str(i)).open('a')
            try:fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
            except BlockingIOError:f.close();continue
            selected=f;break
        if selected is None:time.sleep(0.2)
    try:yield
    finally:
        fcntl.flock(selected,fcntl.LOCK_UN);selected.close()
