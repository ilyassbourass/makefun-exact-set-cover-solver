import math
import os


def _answer(universe, given):
    full = (1 << universe) - 1
    covered = 0
    for bits in given:
        covered |= bits
    if covered != full:
        return -1
    pool = list(dict.fromkeys(m for m in given if m))
    if full in pool:
        return 1
    pool.sort(key=lambda m: (-m.bit_count(), m))
    maximal = []
    maximal_sizes = []
    for bits in pool:
        size = bits.bit_count()
        swallowed = False
        for kept_bits, kept_size in zip(maximal, maximal_sizes):
            if kept_size == size:
                break
            if bits | kept_bits == kept_bits:
                swallowed = True
                break
        if not swallowed:
            maximal.append(bits)
            maximal_sizes.append(size)
    masks = maximal
    count = len(masks)

    freq0 = [0] * universe
    for bits in masks:
        probe = bits
        while probe:
            low = probe & -probe
            freq0[low.bit_length() - 1] += 1
            probe ^= low
    ranking = sorted(range(universe), key=lambda e: (freq0[e], e))
    relabel = [0] * universe
    for new_pos, old_elem in enumerate(ranking):
        relabel[old_elem] = new_pos
    moved = []
    for bits in masks:
        fresh = 0
        probe = bits
        while probe:
            low = probe & -probe
            fresh |= 1 << relabel[low.bit_length() - 1]
            probe ^= low
        moved.append(fresh)
    masks = moved
    masks.sort(key=lambda m: -m.bit_count())

    sets_of = [[] for _ in range(universe)]
    sets_idx = [[] for _ in range(universe)]
    union_of = [0] * universe
    for pos, bits in enumerate(masks):
        probe = bits
        while probe:
            low = probe & -probe
            elem = low.bit_length() - 1
            sets_of[elem].append(bits)
            sets_idx[elem].append(pos)
            union_of[elem] |= bits
            probe ^= low
    freq = [len(x) for x in sets_of]
    sizes = [m.bit_count() for m in masks]
    prefix = [0]
    for sz in sizes:
        prefix.append(prefix[-1] + sz)
    lower = 1
    while prefix[lower] < universe:
        lower += 1
    blocked = 0
    packed = 0
    for elem in range(universe):
        if not union_of[elem] & blocked:
            blocked |= 1 << elem
            packed += 1
    if packed > lower:
        lower = packed
    big = universe > 24 and count > 24
    if big:
        rest = full
        dyn_packed = 0
        while rest:
            chosen = -1
            chosen_key = None
            probe = rest
            while probe:
                low = probe & -probe
                elem = low.bit_length() - 1
                probe ^= low
                key = ((union_of[elem] & rest).bit_count(), freq[elem], elem)
                if chosen_key is None or key < chosen_key:
                    chosen_key = key
                    chosen = elem
            dyn_packed += 1
            rest &= ~union_of[chosen]
        if dyn_packed > lower:
            lower = dyn_packed
        for cap in (2, 3, 4):
            load = [0] * count
            taken = 0
            for elem in range(universe):
                fits = True
                for pos in sets_idx[elem]:
                    if load[pos] >= cap:
                        fits = False
                        break
                if fits:
                    taken += 1
                    for pos in sets_idx[elem]:
                        load[pos] += 1
            bound = -(-taken // cap)
            if bound > lower:
                lower = bound
    widest = [sets_of[e][0].bit_count() for e in range(universe)]
    scale = math.lcm(*set(widest))
    total_w = 0
    for a in widest:
        total_w += scale // a
    frac = -(-total_w // scale)
    if frac > lower:
        lower = frac

    remaining = full
    upper = 0
    top_size = sizes[0]
    while remaining:
        best_gain = -1
        best_bits = 0
        for bits in masks:
            gain = (bits & remaining).bit_count()
            if gain > best_gain:
                best_gain = gain
                best_bits = bits
                if gain == top_size:
                    break
        remaining &= ~best_bits
        upper += 1
    if lower >= upper:
        return upper

    if big:
        elem_w = [(1024 // a) * 8 // f for a, f in zip(widest, freq)]
        mask_w = {}
        for bits in masks:
            acc = 0
            probe = bits
            while probe:
                low = probe & -probe
                acc += elem_w[low.bit_length() - 1]
                probe ^= low
            mask_w[bits] = acc
        for elem in range(universe):
            sets_of[elem].sort(key=lambda m: (-mask_w[m], -m.bit_count(), m))

    max_size = sizes[0]
    by_need = [()] * (max_size + 2)
    tally = [0] * (max_size + 2)
    for sz in sizes:
        tally[sz] += 1
    running = 0
    reach = [0] * (max_size + 2)
    for sz in range(max_size, 0, -1):
        running += tally[sz]
        reach[sz] = running
    all_masks = tuple(masks)
    for need in range(1, max_size + 1):
        by_need[need] = all_masks[:reach[need]]

    nprefix = len(prefix)
    second_pref = prefix[2] if nprefix > 2 else 1 << 30
    third_pref = prefix[3] if nprefix > 3 else 1 << 30

    def search(unc, rem, dead, masks=masks, sets_of=sets_of, pref=prefix,
               by_need=by_need, top=max_size, npref=nprefix, pref2=second_pref, pref3=third_pref):
        if not unc:
            return True
        memo = rem >= 4
        known = -1
        if memo:
            known = dead.get(unc, -1)
            if known >= rem:
                return False
        missing = unc.bit_count()
        if rem < npref and pref[rem] < missing:
            if memo and rem > known:
                dead[unc] = rem
            return False
        if rem == 1:
            elem = (unc & -unc).bit_length() - 1
            for bits in sets_of[elem]:
                if bits & unc == unc:
                    return True
            if memo and rem > known:
                dead[unc] = rem
            return False
        if rem == 3:
            need = (missing + 2) // 3
            if need > top:
                return False
            best = 0
            for bits in by_need[need]:
                gain = (bits & unc).bit_count()
                if gain > best:
                    best = gain
                    if best >= need:
                        break
            if best < need:
                return False
            elem = (unc & -unc).bit_length() - 1
            options = []
            for bits in sets_of[elem]:
                piece = bits & unc
                covered_by = False
                for kept_piece in options:
                    if piece | kept_piece == kept_piece:
                        covered_by = True
                        break
                if not covered_by:
                    options.append(piece)
            for piece in options:
                rest1 = unc ^ piece
                if not rest1:
                    return True
                miss1 = rest1.bit_count()
                if pref2 < miss1:
                    continue
                need2 = (miss1 + 1) // 2
                if need2 > top:
                    continue
                best2 = 0
                for bits in by_need[need2]:
                    gain2 = (bits & rest1).bit_count()
                    if gain2 > best2:
                        best2 = gain2
                        if best2 >= need2:
                            break
                if best2 < need2:
                    continue
                elem2 = (rest1 & -rest1).bit_length() - 1
                options2 = []
                for bits in sets_of[elem2]:
                    piece2 = bits & rest1
                    covered_by = False
                    for kept_piece in options2:
                        if piece2 | kept_piece == kept_piece:
                            covered_by = True
                            break
                    if not covered_by:
                        options2.append(piece2)
                for piece2 in options2:
                    rest2 = rest1 ^ piece2
                    if not rest2:
                        return True
                    elem3 = (rest2 & -rest2).bit_length() - 1
                    for bits in sets_of[elem3]:
                        if bits & rest2 == rest2:
                            return True
            return False
        if rem == 2:
            need = (missing + 1) // 2
            if need > top:
                if memo and rem > known:
                    dead[unc] = rem
                return False
            best = 0
            for bits in by_need[need]:
                gain = (bits & unc).bit_count()
                if gain > best:
                    best = gain
                    if best >= need:
                        break
            if best < need:
                return False
            elem = (unc & -unc).bit_length() - 1
            options = []
            for bits in sets_of[elem]:
                piece = bits & unc
                covered_by = False
                for kept_piece in options:
                    if piece | kept_piece == kept_piece:
                        covered_by = True
                        break
                if not covered_by:
                    options.append(piece)
            for piece in options:
                rest1 = unc ^ piece
                if not rest1:
                    return True
                elem2 = (rest1 & -rest1).bit_length() - 1
                for bits in sets_of[elem2]:
                    if bits & rest1 == rest1:
                        return True
            return False
        if rem == 4:
            need = (missing + 3) // 4
            if need > top:
                if rem > known:
                    dead[unc] = rem
                return False
            best = 0
            for bits in by_need[need]:
                gain = (bits & unc).bit_count()
                if gain > best:
                    best = gain
                    if best >= need:
                        break
            if best < need:
                if rem > known:
                    dead[unc] = rem
                return False
            elem = (unc & -unc).bit_length() - 1
            options = []
            for bits in sets_of[elem]:
                piece = bits & unc
                covered_by = False
                for kept_piece in options:
                    if piece | kept_piece == kept_piece:
                        covered_by = True
                        break
                if not covered_by:
                    options.append(piece)
            options.sort(key=int.bit_count, reverse=True)
            for piece4 in options:
                unc3 = unc ^ piece4
                if not unc3:
                    return True
                miss3 = unc3.bit_count()
                if pref3 < miss3:
                    continue
                need3 = (miss3 + 2) // 3
                if need3 > top:
                    continue
                best3 = 0
                for bits in by_need[need3]:
                    gain3 = (bits & unc3).bit_count()
                    if gain3 > best3:
                        best3 = gain3
                        if best3 >= need3:
                            break
                if best3 < need3:
                    continue
                elem3 = (unc3 & -unc3).bit_length() - 1
                options3 = []
                for bits in sets_of[elem3]:
                    piece3 = bits & unc3
                    covered_by = False
                    for kept_piece in options3:
                        if piece3 | kept_piece == kept_piece:
                            covered_by = True
                            break
                    if not covered_by:
                        options3.append(piece3)
                for piece3 in options3:
                    unc2 = unc3 ^ piece3
                    if not unc2:
                        return True
                    miss2 = unc2.bit_count()
                    if pref2 < miss2:
                        continue
                    need2 = (miss2 + 1) // 2
                    if need2 > top:
                        continue
                    best2 = 0
                    for bits in by_need[need2]:
                        gain2 = (bits & unc2).bit_count()
                        if gain2 > best2:
                            best2 = gain2
                            if best2 >= need2:
                                break
                    if best2 < need2:
                        continue
                    elem2 = (unc2 & -unc2).bit_length() - 1
                    options2 = []
                    for bits in sets_of[elem2]:
                        piece2 = bits & unc2
                        covered_by = False
                        for kept_piece in options2:
                            if piece2 | kept_piece == kept_piece:
                                covered_by = True
                                break
                        if not covered_by:
                            options2.append(piece2)
                    for piece2 in options2:
                        unc1 = unc2 ^ piece2
                        if not unc1:
                            return True
                        elem1 = (unc1 & -unc1).bit_length() - 1
                        for bits in sets_of[elem1]:
                            if bits & unc1 == unc1:
                                return True
            if rem > known:
                dead[unc] = rem
            return False
        elem = (unc & -unc).bit_length() - 1
        options = []
        for bits in sets_of[elem]:
            piece = bits & unc
            covered_by = False
            for kept_piece in options:
                if piece | kept_piece == kept_piece:
                    covered_by = True
                    break
            if not covered_by:
                options.append(piece)
        options.sort(key=int.bit_count, reverse=True)
        for piece in options:
            if search(unc ^ piece, rem - 1, dead):
                return True
        if rem > known:
            dead[unc] = rem
        return False

    dead = {}
    for trial in range(lower, upper):
        if search(full, trial, dead):
            return trial
    return upper


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    names = sorted(n for n in os.listdir(in_dir) if n.endswith(".in"))
    if not names:
        names = sorted(os.listdir(in_dir))
    name = names[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        numbers = list(map(int, fh.read().split()))
    answers = []
    if numbers:
        bit = [1 << e for e in range(64)]
        cursor = 1
        for _ in range(numbers[0]):
            size_u = numbers[cursor]
            size_m = numbers[cursor + 1]
            cursor += 2
            subsets = []
            for _i in range(size_m):
                width = numbers[cursor]
                cursor += 1
                bits = 0
                for off in range(width):
                    bits |= bit[numbers[cursor + off]]
                cursor += width
                subsets.append(bits)
            answers.append(str(_answer(size_u, subsets)))
    os.makedirs(out_dir, exist_ok=True)
    stem = name[:-3] if name.endswith(".in") else name
    payload = ("\n".join(answers) + ("\n" if answers else "")).encode()
    with open(os.path.join(out_dir, stem + ".out"), "wb") as fh:
        fh.write(payload)


if __name__ == "__main__":
    main()
