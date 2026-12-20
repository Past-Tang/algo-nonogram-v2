# v2: Zero-stdlib-py-import BigInt placement-bitset Nonogram solver.
from _functools import reduce
from _operator import and_, or_
import gc

gc.disable()
try:
    from posix import (
        environ as _env,
        listdir as _listdir,
        open as _open,
        read as _read,
        write as _write,
        close as _close,
        _exit,
        O_RDONLY as _ORD,
        O_WRONLY as _OWR,
        O_CREAT as _OCR,
        O_TRUNC as _OTR,
    )
    _OB = 0
except ImportError:
    from nt import (
        environ as _env,
        listdir as _listdir,
        open as _open,
        read as _read,
        write as _write,
        close as _close,
        _exit,
        O_RDONLY as _ORD,
        O_WRONLY as _OWR,
        O_CREAT as _OCR,
        O_TRUNC as _OTR,
        O_BINARY as _OB,
    )


def gen_line_masks(length, runs):
    if not runs:
        return (0,)
    n_runs = len(runs)
    if n_runs == 1:
        ln = runs[0]
        rb = (1 << ln) - 1
        return tuple([rb << p for p in range(length - ln + 1)])
    rem_min = [0] * n_runs
    acc = 0
    for i in range(n_runs - 1, 0, -1):
        acc += runs[i] + 1
        rem_min[i - 1] = acc
    if n_runs == 2:
        l0, l1 = runs
        b0 = (1 << l0) - 1
        b1 = (1 << l1) - 1
        st0 = l0 + 1
        mp0 = length - l0 - rem_min[0]
        mp1 = length - l1
        out = []
        app = out.append
        for p0 in range(mp0 + 1):
            m0 = b0 << p0
            rb1 = b1 << (p0 + st0)
            for _ in range(p0 + st0, mp1 + 1):
                app(m0 | rb1)
                rb1 <<= 1
        return tuple(out)
    # Iterative layer expansion (zero recursive call frames)
    cur = [(0, 0)]
    for idx in range(n_runs - 1):
        ln = runs[idx]
        b = (1 << ln) - 1
        st = ln + 1
        mp = length - ln - rem_min[idx]
        nxt = []
        napp = nxt.append
        for s, m in cur:
            rb = b << s
            for p in range(s, mp + 1):
                napp((p + st, m | rb))
                rb <<= 1
        cur = nxt
    ln = runs[-1]
    b = (1 << ln) - 1
    mp = length - ln
    out = []
    app = out.append
    for s, m in cur:
        rb = b << s
        for _ in range(s, mp + 1):
            app(m | rb)
            rb <<= 1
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
            lnx = len(nxt)
            if lnx == 1:
                a1 = o1 = nxt[0]
            elif lnx == 2:
                p0, p1 = nxt
                a1 = p0 & p1
                o1 = p0 | p1
            elif lnx == 3:
                p0, p1, p2 = nxt
                a1 = p0 & p1 & p2
                o1 = p0 | p1 | p2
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
            for idx_o, fill in enumerate(order):
                if idx_o == 0:
                    ncd = cd[:]
                    nk1 = k1[:]
                    nkn = kn[:]
                else:
                    ncd = cd
                    nk1 = k1
                    nkn = kn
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
    eg = _env.get
    in_dir = eg("MAKEFUN_INPUT_DIR") or eg(b"MAKEFUN_INPUT_DIR") or "/input"
    out_dir = eg("MAKEFUN_OUTPUT_DIR") or eg(b"MAKEFUN_OUTPUT_DIR") or "/output"
    if isinstance(in_dir, bytes):
        in_dir = in_dir.decode()
    if isinstance(out_dir, bytes):
        out_dir = out_dir.decode()

    fname = _listdir(in_dir)[0]
    fd = _open(in_dir + "/" + fname, _ORD | _OB)
    raw = _read(fd, 4096)
    _close(fd)

    out_bytes = solve_nonogram(raw)
    stem = fname[:-3] if fname.endswith(".in") else fname
    ofd = _open(
        out_dir + "/" + stem + ".out",
        _OWR | _OCR | _OTR | _OB,
        0o644,
    )
    _write(ofd, out_bytes)
    _close(ofd)
    _exit(0)


if __name__ == "__main__":
    main()
