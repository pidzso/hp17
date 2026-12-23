# limits.py : resource limits shared by several programs of this folder (below-normal priority, 2 logical CPUs,
# 6 GB of memory, wall-clock deadline). On Windows the limits are set through the Win32 API; elsewhere the
# process is niced and its address space is capped. The limits do not affect any result.
import os, sys, time, ctypes

for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_k] = "2"

T0 = time.monotonic()
DEADLINE = 1100.0  # seconds


def _apply_windows(mem_gb):
    from ctypes import wintypes

    class _IO(ctypes.Structure):
        _fields_ = [(n, ctypes.c_ulonglong) for n in ("a", "b", "c", "d", "e", "f")]

    class _BASIC(ctypes.Structure):
        _fields_ = [("PerProcessUserTimeLimit", ctypes.c_longlong), ("PerJobUserTimeLimit", ctypes.c_longlong),
                    ("LimitFlags", wintypes.DWORD), ("MinimumWorkingSetSize", ctypes.c_size_t),
                    ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", wintypes.DWORD),
                    ("Affinity", ctypes.c_size_t), ("PriorityClass", wintypes.DWORD), ("SchedulingClass", wintypes.DWORD)]

    class _EXT(ctypes.Structure):
        _fields_ = [("Basic", _BASIC), ("Io", _IO), ("ProcessMemoryLimit", ctypes.c_size_t),
                    ("JobMemoryLimit", ctypes.c_size_t), ("PeakProcessMemoryUsed", ctypes.c_size_t),
                    ("PeakJobMemoryUsed", ctypes.c_size_t)]

    k32 = ctypes.WinDLL("kernel32", use_last_error=True)
    k32.GetCurrentProcess.restype = wintypes.HANDLE
    h = k32.GetCurrentProcess()
    k32.SetPriorityClass.argtypes = [wintypes.HANDLE, wintypes.DWORD]
    ok1 = k32.SetPriorityClass(h, 0x00004000)  # BELOW_NORMAL_PRIORITY_CLASS
    k32.SetProcessAffinityMask.argtypes = [wintypes.HANDLE, ctypes.c_size_t]
    ok2 = k32.SetProcessAffinityMask(h, 0x3)  # two logical processors
    k32.CreateJobObjectW.restype = wintypes.HANDLE
    k32.CreateJobObjectW.argtypes = [ctypes.c_void_p, wintypes.LPCWSTR]
    job = k32.CreateJobObjectW(None, None)
    info = _EXT()
    info.Basic.LimitFlags = 0x100  # JOB_OBJECT_LIMIT_PROCESS_MEMORY
    info.ProcessMemoryLimit = int(mem_gb * (1 << 30))
    k32.SetInformationJobObject.argtypes = [wintypes.HANDLE, ctypes.c_int, ctypes.c_void_p, wintypes.DWORD]
    ok3 = k32.SetInformationJobObject(job, 9, ctypes.byref(info), ctypes.sizeof(info))
    k32.AssignProcessToJobObject.argtypes = [wintypes.HANDLE, wintypes.HANDLE]
    ok4 = k32.AssignProcessToJobObject(job, h)
    return "priority=%s affinity2=%s memjob=%s assigned=%s" % (bool(ok1), bool(ok2), bool(ok3), bool(ok4))


def _apply_posix(mem_gb):
    msg = []
    try:
        os.nice(5); msg.append("nice=5")
    except OSError:
        msg.append("nice=failed")
    try:
        os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2]); msg.append("affinity2=True")
    except (AttributeError, OSError):
        msg.append("affinity2=n/a")
    try:
        import resource
        lim = int(mem_gb * (1 << 30))
        resource.setrlimit(resource.RLIMIT_AS, (lim, lim)); msg.append("memlimit=True")
    except (ImportError, ValueError, OSError):
        msg.append("memlimit=n/a")
    return " ".join(msg)


def apply(mem_gb=6, deadline=1100.0):
    global DEADLINE
    DEADLINE = deadline
    msg = _apply_windows(mem_gb) if os.name == "nt" else _apply_posix(mem_gb)
    print("limits: %s deadline=%ds" % (msg, deadline), flush=True)


def tick():
    if time.monotonic() - T0 > DEADLINE:
        name = os.path.splitext(os.path.basename(sys.argv[0]))[0]
        print("%s: FAIL (timeout after %.0f s)" % (name, time.monotonic() - T0), flush=True)
        sys.exit(1)


def elapsed():
    return time.monotonic() - T0
