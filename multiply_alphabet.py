# multiply_alphabet.py : Fillmore et al. Theorem 5.1 / Corollary 5.2 applied to the (12,2,3) word words/binary_d3.txt: w = 2*v + u^(k^9),
# v without wildcards a (k,9,384)-perfect necklace.
# usage: python multiply_alphabet.py k      writes out/binary_12_<2k>_3.txt ; the perfect necklace is an Euler tour of the astute graph G(k,8,384).
import sys, os, importlib.util

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
_s = importlib.util.spec_from_file_location("limits", os.path.join(HERE, "limits.py"))
lim = importlib.util.module_from_spec(_s); _s.loader.exec_module(lim)
import numpy as np


def necklace(k, m, t):
    # Euler tour of G(k, m, t): vertices (x in Z_k^m, s in Z_t), edges y: (x,s) -> (x*k+y mod k^m, s+1). Returns the labels, length t*k^(m+1).
    K = k ** m; V = K * t
    used = bytearray(V); stack = [0]; out = []
    it = 0
    while stack:
        it += 1
        if not (it & 16383):
            lim.tick()
        v = stack[-1]; y = used[v]
        if y < k:
            used[v] = y + 1
            x, s = divmod(v, t)
            stack.append(((x * k + y) % K) * t + (s + 1) % t)
        else:
            out.append(stack.pop())
    out.reverse()
    assert out[0] == out[-1] and len(out) - 1 == V * k
    return np.array([(v // t) % k for v in out[1:]], dtype=np.int64)


def main():
    k = int(sys.argv[1]); lim.apply()
    u = open(os.path.join(HERE, "words", "binary_d3.txt")).read().strip()
    n, a, d = 12, 2, 3
    N = len(u); t = sum(1 for c in u if c != "*")
    assert N == a ** (n - d) and t == (n - d) * a ** (n - d) // n
    lab = necklace(k, n - d - 1, t)
    T = lab.size
    assert T == t * k ** (n - d)
    # check Definition 2.2 directly: for every residue j mod t, the (n-d)-windows at positions = j mod t are all the k^(n-d) words
    val = np.zeros(T, dtype=np.int64)
    for j in range(n - d):
        val += np.roll(lab, -j) * (k ** (n - d - 1 - j))
    cols = np.sort(val.reshape(k ** (n - d), t), axis=0)
    perfect = bool((cols == np.arange(k ** (n - d))[:, None]).all())
    print("(%d,%d,%d)-perfect necklace, length %d: %s  [%.1f s]" % (k, n - d, t, T, "CHECKED" if perfect else "NOT PERFECT", lim.elapsed()), flush=True)
    assert perfect
    rep = k ** (n - d)
    ub = np.frombuffer((u * rep).encode("ascii"), dtype=np.uint8)
    star = ub == ord("*")
    w = ub.astype(np.int64) - ord("0")
    w[~star] += a * lab                      # a*v + u^(k^(n-d)), wildcards stay wildcards
    chars = (w + ord("0")).astype(np.uint8); chars[star] = ord("*")
    os.makedirs(os.path.join(HERE, "out"), exist_ok=True)
    path = os.path.join(HERE, "out", "binary_12_%d_3.txt" % (a * k))
    with open(path, "wb") as f:
        f.write(chars.tobytes())
    print("wrote %s: length %d = %d^9, letters 0..%d  [%.1f s]" % (os.path.basename(path), chars.size, a * k, a * k - 1, lim.elapsed()))
    print("multiply_alphabet: PASS (perfect necklace checked; wrote out/binary_12_%d_3.txt, length %d)" % (a * k, chars.size))


main()
