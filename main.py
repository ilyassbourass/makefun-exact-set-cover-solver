import math
import os
import sys

sys.setrecursionlimit(10000)


def solve_one(U, raw_masks):
    full = (1 << U) - 1
    union_all = 0
    for m in raw_masks:
        union_all |= m
    if union_all != full:
        return -1
    seen = set()
    masks = []
    for m in raw_masks:
        if m and m not in seen:
            seen.add(m)
            masks.append(m)
    if full in seen:
        return 1
    masks.sort(key=lambda m: (-m.bit_count(), m))
    maximal = []
    kept_sizes = []
    for m in masks:
        sz = m.bit_count()
        dominated = False
        for km, kz in zip(maximal, kept_sizes):
            if kz == sz:
                break
            if m | km == km:
                dominated = True
                break
        if not dominated:
            maximal.append(m)
            kept_sizes.append(sz)
    masks = maximal
    nm = len(masks)

    elem_masks = [[] for _ in range(U)]
    elem_idx = [[] for _ in range(U)]
    conflict = [0] * U
    for i, m in enumerate(masks):
        mm = m
        while mm:
            b = mm & -mm
            e = b.bit_length() - 1
            elem_masks[e].append(m)
            elem_idx[e].append(i)
            conflict[e] |= m
            mm ^= b
    for e in range(U):
        elem_masks[e].sort(key=lambda m: (-m.bit_count(), m))
    freq = [len(x) for x in elem_masks]
    groups = []
    for f in sorted(set(freq)):
        gm = 0
        for e in range(U):
            if freq[e] == f:
                gm |= 1 << e
        groups.append(gm)
    order = sorted(range(U), key=lambda e: (freq[e], e))

    sizes = sorted((m.bit_count() for m in masks), reverse=True)
    pref = [0]
    for s in sizes:
        pref.append(pref[-1] + s)
    lb = next(t for t in range(1, len(pref)) if pref[t] >= U)

    picked = 0
    cnt = 0
    for e in order:
        if not (conflict[e] & picked):
            picked |= 1 << e
            cnt += 1
    if cnt > lb:
        lb = cnt

    cand = full
    cnt = 0
    while cand:
        be = -1
        bk = None
        mm = cand
        while mm:
            b = mm & -mm
            e = b.bit_length() - 1
            mm ^= b
            key = ((conflict[e] & cand).bit_count(), freq[e], e)
            if bk is None or key < bk:
                bk = key
                be = e
        cnt += 1
        cand &= ~conflict[be]
    if cnt > lb:
        lb = cnt

    for tt in (2, 3, 4):
        cntset = [0] * nm
        x = 0
        for e in order:
            idxs = elem_idx[e]
            ok = True
            for i in idxs:
                if cntset[i] >= tt:
                    ok = False
                    break
            if ok:
                x += 1
                for i in idxs:
                    cntset[i] += 1
        b = -(-x // tt)
        if b > lb:
            lb = b

    avals = [elem_masks[e][0].bit_count() for e in range(U)]
    scale = math.lcm(*set(avals))
    wsum = 0
    for a in avals:
        wsum += scale // a
    f = -(-wsum // scale)
    if f > lb:
        lb = f

    unc = full
    ub = 0
    while unc:
        bm = 0
        bg = -1
        for m in masks:
            g = (m & unc).bit_count()
            if g > bg:
                bg = g
                bm = m
        unc &= ~bm
        ub += 1
    if lb >= ub:
        return ub

    npref = len(pref)

    def dfs(unc, rem, fail, masks=masks, pref=pref, elem_masks=elem_masks,
            groups=groups, npref=npref):
        if not unc:
            return True
        prev = fail.get(unc)
        if prev is not None and prev >= rem:
            return False
        pc = unc.bit_count()
        if rem < npref and pref[rem] < pc:
            if prev is None or rem > prev:
                fail[unc] = rem
            return False
        if rem == 1:
            e = -1
            for gm in groups:
                x = unc & gm
                if x:
                    e = (x & -x).bit_length() - 1
                    break
            for m in elem_masks[e]:
                if m & unc == unc:
                    return True
            if prev is None or rem > prev:
                fail[unc] = rem
            return False
        need = (pc + rem - 1) // rem
        gmax = 0
        for m in masks:
            g = (m & unc).bit_count()
            if g > gmax:
                gmax = g
                if gmax >= need:
                    break
        if gmax < need:
            if prev is None or rem > prev:
                fail[unc] = rem
            return False
        e = -1
        for gm in groups:
            x = unc & gm
            if x:
                e = (x & -x).bit_length() - 1
                break
        kept = []
        for m in elem_masks[e]:
            g = m & unc
            dominated = False
            for kg in kept:
                if g | kg == kg:
                    dominated = True
                    break
            if not dominated:
                kept.append(g)
        if rem == 2:
            for g in kept:
                unc2 = unc ^ g
                if not unc2:
                    return True
                e2 = -1
                for gm in groups:
                    x = unc2 & gm
                    if x:
                        e2 = (x & -x).bit_length() - 1
                        break
                for m2 in elem_masks[e2]:
                    if m2 & unc2 == unc2:
                        return True
            if prev is None or rem > prev:
                fail[unc] = rem
            return False
        for g in kept:
            if dfs(unc ^ g, rem - 1, fail):
                return True
        if prev is None or rem > prev:
            fail[unc] = rem
        return False

    for k in range(lb, ub + 1):
        if dfs(full, k, {}):
            return k
    return ub


def main():
    inp_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = sorted(n for n in os.listdir(inp_dir) if n.endswith(".in"))
    if not names:
        names = sorted(os.listdir(inp_dir))
    name = names[0]
    with open(os.path.join(inp_dir, name), "rb") as f:
        data = f.read()
    ints = list(map(int, data.split()))
    answers = []
    if ints:
        t = ints[0]
        pos = 1
        for _ in range(t):
            U = ints[pos]
            M = ints[pos + 1]
            pos += 2
            raw = []
            for _i in range(M):
                k = ints[pos]
                pos += 1
                mask = 0
                for _j in range(k):
                    mask |= 1 << ints[pos]
                    pos += 1
                raw.append(mask)
            answers.append(str(solve_one(U, raw)))
    os.makedirs(out_dir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    out = ("\n".join(answers) + ("\n" if answers else "")).encode()
    with open(os.path.join(out_dir, stem + ".out"), "wb") as f:
        f.write(out)


if __name__ == "__main__":
    main()
