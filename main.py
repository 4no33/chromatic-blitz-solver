import os, sys
sys.setrecursionlimit(100000)
BIT = [1 << i for i in range(64)]

def dsatur_greedy(a, al, m, deg):
    sat = [0] * m
    satc = [0] * m
    done = [False] * m
    used = 0
    for _ in range(m):
        bv = -1; bkey = -1
        for v in range(m):
            if not done[v]:
                key = satc[v] * 64 + deg[v]
                if key > bkey:
                    bkey = key; bv = v
        f = sat[bv]
        c = ((~f) & -(~f)).bit_length() - 1
        done[bv] = True
        if c + 1 > used:
            used = c + 1
        bit = BIT[c]
        for u in al[bv]:
            if not sat[u] & bit:
                sat[u] |= bit
                satc[u] += 1
    return used

def greedy_clique(a, m, deg):
    best = 1
    best_set = [0]
    order = sorted(range(m), key=lambda v: -deg[v])
    for s in order[:2]:
        cand = a[s]
        clique = [s]
        while cand:
            bv = -1; bd = -1
            c = cand
            while c:
                b = c & -c
                v = b.bit_length() - 1
                d = (a[v] & cand).bit_count()
                if d > bd:
                    bd = d; bv = v
                c ^= b
            clique.append(bv)
            cand &= a[bv]
        if len(clique) > best:
            best = len(clique)
            best_set = clique
    return best, best_set

def max_clique(a, m, deg, lb, lb_set):
    best = [lb]
    best_set = [lb_set]
    verts = sorted(range(m), key=lambda v: deg[v])

    def color_sort(P):
        order = []
        bounds = []
        color = 0
        p = P
        while p:
            color += 1
            avail = p[:]
            chosen = []
            while avail:
                v = avail.pop()
                chosen.append(v)
                order.append(v)
                bounds.append(color)
                av = a[v]
                avail = [u for u in avail if not (av >> u) & 1]
            cs = set(chosen)
            p = [u for u in p if u not in cs]
        return order, bounds

    def expand(R, Rset, order, bounds):
        for i in range(len(order) - 1, -1, -1):
            if R + bounds[i] <= best[0]:
                return
            v = order[i]
            av = a[v]
            newP = [u for u in order[:i] if (av >> u) & 1]
            if newP:
                no, nb = color_sort(newP)
                expand(R + 1, Rset + [v], no, nb)
            elif R + 1 > best[0]:
                best[0] = R + 1
                best_set[0] = Rset + [v]

    order, bounds = color_sort(verts)
    expand(0, [], order, bounds)
    return best[0], best_set[0]

def dsatur_decide(a, al, m, deg, k, clique):
    color = [-1] * m
    sat = [0] * m
    satc = [0] * m
    used = 0
    for c, v in enumerate(clique):
        color[v] = c
        used = c + 1
        bit = BIT[c]
        for u in al[v]:
            if not sat[u] & bit:
                sat[u] |= bit
                satc[u] += 1
    full = (1 << k) - 1

    def rec(colored, used):
        if colored == m:
            return True
        bv = -1; bkey = -1
        for v in range(m):
            if color[v] < 0:
                s = satc[v]
                if s >= k:
                    return False
                key = s * 64 + deg[v]
                if key > bkey:
                    bkey = key; bv = v
        avail = full & ~sat[bv]
        if used < k:
            avail &= (1 << (used + 1)) - 1
        nbrs = al[bv]
        while avail:
            b = avail & -avail
            avail ^= b
            c = b.bit_length() - 1
            color[bv] = c
            changed = []
            ok = True
            for u in nbrs:
                if color[u] < 0 and not sat[u] & b:
                    sat[u] |= b
                    satc[u] += 1
                    changed.append(u)
                    if satc[u] >= k:
                        ok = False
            if ok and rec(colored + 1, used + (1 if c == used else 0)):
                return True
            for u in changed:
                sat[u] &= ~b
                satc[u] -= 1
            color[bv] = -1
        return False

    return rec(len(clique), used)

def solve_comp(a, m):
    if m <= 2:
        return m if m < 2 or (a[0] >> 1) & 1 else 1
    deg = [x.bit_count() for x in a]
    al = []
    for v in range(m):
        lst = []
        nb = a[v]
        while nb:
            b = nb & -nb
            lst.append(b.bit_length() - 1)
            nb ^= b
        al.append(lst)
    ub = dsatur_greedy(a, al, m, deg)
    lb, lb_set = greedy_clique(a, m, deg)
    if lb >= ub:
        return ub
    om, clique = max_clique(a, m, deg, lb, lb_set)
    if om >= ub:
        return ub
    for k in range(om, ub):
        if dsatur_decide(a, al, m, deg, k, clique):
            return k
    return ub

def solve_graph(n, adj):
    if n == 0:
        return 0
    seen = 0
    best = 0
    full = (1 << n) - 1
    while seen != full:
        rest = full & ~seen
        v = (rest & -rest).bit_length() - 1
        comp = 0
        stack = BIT[v]
        while stack:
            b = stack & -stack
            stack ^= b
            if comp & b:
                continue
            comp |= b
            stack |= adj[b.bit_length() - 1] & ~comp
        seen |= comp
        if comp == full:
            chi = solve_comp(adj, n)
        else:
            verts = []
            c = comp
            while c:
                b = c & -c
                verts.append(b.bit_length() - 1)
                c ^= b
            pos = {v: i for i, v in enumerate(verts)}
            m = len(verts)
            a = [0] * m
            for i, v in enumerate(verts):
                mask = 0
                nb = adj[v] & comp
                while nb:
                    b = nb & -nb
                    mask |= BIT[pos[b.bit_length() - 1]]
                    nb ^= b
                a[i] = mask
            chi = solve_comp(a, m)
        if chi > best:
            best = chi
    return best

def main():
    inp = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    out = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    name = os.listdir(inp)[0]
    data = open(os.path.join(inp, name), 'rb').read()
    nums = list(map(int, data.split()))
    i = 1
    ans = []
    bit = BIT
    for _ in range(nums[0]):
        n = nums[i]; mm = nums[i+1]; i += 2
        adj = [0] * n
        end = i + 2 * mm
        while i < end:
            u = nums[i]; v = nums[i+1]; i += 2
            if u != v:
                adj[u] |= bit[v]
                adj[v] |= bit[u]
        ans.append(str(solve_graph(n, adj)))
    os.makedirs(out, exist_ok=True)
    oname = name[:-3] + '.out' if name.endswith('.in') else name + '.out'
    with open(os.path.join(out, oname), 'w') as f:
        f.write('\n'.join(ans) + '\n')

if __name__ == '__main__':
    main()
