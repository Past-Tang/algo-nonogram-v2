# v1: Zero-stdlib-py-import BigInt placement-bitset Nonogram solver.
from _functools import reduce
from _operator import and_, or_
import gc
import sys


def gen_line_masks(length, runs):
    if not runs:
        return (0,)
    n_runs = len(runs)
    rem_min = [0] * n_runs
    acc = 0
    for i in range(n_runs - 1, 0, -1):
        acc += runs[i] + 1
        rem_min[i - 1] = acc
    out = []
    app = out.append

    def rec(idx, s, m):
        ln = runs[idx]
        rb = ((1 << ln) - 1) << s
        mp = length - ln - rem_min[idx]
        if idx == n_runs - 1:
            for _ in range(s, mp + 1):
                app(m | rb)
                rb <<= 1
        else:
            st = ln + 1
            for p in range(s, mp + 1):
                rec(idx + 1, p + st, m | rb)
                rb <<= 1

    rec(0, 0, 0)
    return tuple(out)


def solve_nonogram(raw, hold=None):
    lines = raw.splitlines()
    hdr = lines[0].split()
    rows = int(hdr[0])
    cols = int(hdr[1])
    n_tot = rows + cols

    line_cache = {}
    cands = [None] * n_tot
    all_m = [0] * n_tot
    orth_base = [0] * n_tot
    self_bit = [0] * n_tot

    all_r = (1 << rows) - 1
    all_c = (1 << cols) - 1

    for i in range(n_tot):
        nums = [int(x) for x in lines[1 + i].split()]
        cl = () if nums == [0] else tuple(nums)
        ln = cols if i < rows else rows
        key = (ln, cl)
        got = line_cache.get(key)
        if got is None:
            got = gen_line_masks(ln, cl)
            line_cache[key] = got
        cands[i] = got
        if i < rows:
            all_m[i] = all_c
            orth_base[i] = rows
            self_bit[i] = 1 << i
        else:
            all_m[i] = all_r
            orth_base[i] = 0
            self_bit[i] = 1 << (i - rows)

    bit_idx = {1 << i: i for i in range(16)}
    k1_arr = [0] * n_tot
    kn_arr = [0] * n_tot

    # Unified single-loop row/col propagator with C _functools.reduce intersection
    def propagate(cd, k1, kn, dirty, unseen=0):
        while dirty:
            lb = dirty & -dirty
            dirty ^= lb
            i = lb.bit_length() - 1
            kni = kn[i]
            k1i = k1[i]
            old_l = cd[i]
            nxt = [p for p in old_l if (p & kni) == k1i] if kni else old_l
            if not nxt:
                return False
            if len(nxt) == len(old_l) and not (unseen & lb):
                continue
            unseen &= ~lb
            if len(nxt) == 1:
                a1 = o1 = nxt[0]
            else:
                a1 = reduce(and_, nxt)
                o1 = reduce(or_, nxt)
            cd[i] = nxt

            n1 = a1 & ~kni
            n0 = (all_m[i] ^ o1) & ~kni
            if n1 or n0:
                ob = orth_base[i]
                sb = self_bit[i]
                if n1:
                    k1[i] |= n1
                    kn[i] |= n1
                    dirty |= n1 << ob
                    t = n1
                    while t:
                        b = t & -t
                        t ^= b
                        j = ob + bit_idx[b]
                        k1[j] |= sb
                        kn[j] |= sb
                if n0:
                    kn[i] |= n0
                    dirty |= n0 << ob
                    t = n0
                    while t:
                        b = t & -t
                        t ^= b
                        kn[ob + bit_idx[b]] |= sb
        return True

    all_tot = (1 << n_tot) - 1
    if not propagate(cands, k1_arr, kn_arr, all_tot, all_tot):
        return b""

    if all(kn_arr[r] == all_c for r in range(rows)):
        sol = k1_arr
    else:
        def search(cd, k1, kn):
            br = -1
            bc = -1
            best = 1 << 60
            c_lens = [len(cd[rows + c]) for c in range(cols)]
            for r in range(rows):
                u = all_c ^ kn[r]
                if u:
                    lr = len(cd[r])
                    while u:
                        cb = u & -u
                        u ^= cb
                        c = bit_idx[cb]
                        sc = lr * c_lens[c]
                        if sc < best:
                            best = sc
                            br = r
                            bc = c
                            if sc <= 4:
                                break
                    if best <= 4:
                        break
            if br < 0:
                return k1

            rb = 1 << br
            cb = 1 << bc
            ci = rows + bc
            d_init = rb | (1 << ci)
            order = (True, False) if (cd[br][0] & cb) else (False, True)
            for fill in order:
                ncd = cd[:]
                nk1 = k1[:]
                nkn = kn[:]
                nkn[br] |= cb
                nkn[ci] |= rb
                if fill:
                    nk1[br] |= cb
                    nk1[ci] |= rb
                if propagate(ncd, nk1, nkn, d_init):
                    res = search(ncd, nk1, nkn)
                    if res is not None:
                        return res
            return None

        sol = search(cands, k1_arr, kn_arr)

    if hold is not None:
        hold.append((line_cache, cands))
    out_rows = []
    if sol is not None:
        for r in range(rows):
            rm = sol[r]
            row_ba = bytearray(b"." * cols)
            while rm:
                cb = rm & -rm
                rm ^= cb
                row_ba[cb.bit_length() - 1] = 35  # '#'
            out_rows.append(bytes(row_ba))
    return b"\n".join(out_rows) + b"\n"


def main():
    gc.disable()
    is_win = "posix" not in sys.builtin_module_names
    os_mod = __import__("nt" if is_win else "posix")
    env = os_mod.environ
    if is_win:
        in_dir = env.get("MAKEFUN_INPUT_DIR", "/input")
        out_dir = env.get("MAKEFUN_OUTPUT_DIR", "/output")
        sep = "\\"
        o_bin = os_mod.O_BINARY
    else:
        in_dir = env.get(b"MAKEFUN_INPUT_DIR", b"/input").decode()
        out_dir = env.get(b"MAKEFUN_OUTPUT_DIR", b"/output").decode()
        sep = "/"
        o_bin = 0

    fname = os_mod.listdir(in_dir)[0]
    fd = os_mod.open(in_dir + sep + fname, os_mod.O_RDONLY | o_bin)
    size = os_mod.fstat(fd).st_size
    raw = os_mod.read(fd, size)
    while len(raw) < size:
        raw += os_mod.read(fd, size - len(raw))
    os_mod.close(fd)

    hold = []
    out_bytes = solve_nonogram(raw, hold)
    stem = fname[:-3] if fname.endswith(".in") else fname
    ofd = os_mod.open(
        out_dir + sep + stem + ".out",
        os_mod.O_WRONLY | os_mod.O_CREAT | os_mod.O_TRUNC | o_bin,
        0o644,
    )
    os_mod.write(ofd, out_bytes)
    os_mod.close(ofd)
    os_mod._exit(0)


if __name__ == "__main__":
    main()
