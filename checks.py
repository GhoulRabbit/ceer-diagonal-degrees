"""Finite checks for ceer diagonals. Python 3.10+, standard library."""
from itertools import combinations, product

def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for label in range(max(p, default=-1) + 2):
            yield p + (label,)

def join(p, u, v):
    return tuple(p[u] if x == p[v] else x for x in p)

def protects():
    # The first a numbers are protected. Input a is the current probe.
    total = 0
    for n in range(4, 8):
        for p in partitions(n):
            for a in range(2, n):
                protected = set(p[:a])
                if len(protected) != a or p[a] in protected:
                    continue
                parts = [[i for i in range(n) if p[i] == c] for c in protected]
                parts += [[i for i in range(n) if p[i] not in protected]]
                for part in parts:
                    for mask in range(1, 1 << len(part)):
                        outputs = [j for i,j in enumerate(part) if mask >> i & 1]
                        q = p
                        for j in outputs:
                            q = join(q, a, j)
                        assert len(set(q[:a])) == a
                        assert all(q[a] == q[j] for j in outputs)
                        total += 1
    return total

def pruning():
    # The two selected rows may use different pairs of column indices.
    for mask in range(1 << 16):
        counts = [(mask >> (4*i) & 15).bit_count() for i in range(4)]
        assert sum(x >= 2 for x in counts) >= 2 or sum(x <= 2 for x in counts) >= 2
    # Verify that exact leaves need not preserve smallness in dimension two.
    b = {(a,b) for a,b in product(range(4), range(2)) if a // 2 == b}
    assert all(sum((a,v) in b for a in range(4)) >= 2 for v in range(2))
    assert all(sum((u,v) in b for v in range(2)) < 2 for u in range(4))
    return 1 << 16

def marked():
    # Test all nontrivial histories of strict pair mergers on five labels.
    n = 5
    pairs = list(combinations(range(n),2))
    def visit(e, f, old, embedding, projection):
        a,b = next((p for p in pairs if e[p[0]] != e[p[1]]), (None,None))
        if a is None:
            return 0
        if (a,b) != old:
            f = tuple(f[1] if v == f[1] else f[0] for v in f)
            projection = tuple(b if v == f[1] else a for v in f)
            embedding = {a: 0, b: 1}
            for i in range(n):
                if i not in embedding:
                    embedding[i] = len(f)
                    f = f + (len(f),)
                    projection = projection + (i,)
        for i,j in pairs:
            if e[i] == e[j]:
                f = join(f, embedding[i], embedding[j])
        assert f[0] != f[1]
        assert all(projection[embedding[i]] == i for i in range(n))
        assert all((f[i] == f[j]) == (e[projection[i]] == e[projection[j]])
                   for i,j in combinations(range(len(f)),2))
        return 1 + sum(visit(join(e,i,j), f, (a,b), embedding, projection)
                       for i,j in pairs if e[i] != e[j])
    return visit(tuple(range(n)), (0,1), None, None, None)

def reset():
    # Check each possible local output after collapsing an initial segment.
    total = 0
    for e in partitions(5):
        if max(e) == 0:
            continue
        for r in range(9):
            projection = (0,)*(r+1) + tuple(range(5))
            q = tuple(e[i] for i in projection)
            assert all(y > r for y in range(len(q)) if q[0] != q[y])
            for x in range(5):
                for y in range(len(q)):
                    if q[r+1+x] != q[y]:
                        assert e[x] != e[projection[y]]
                        total += 1
    return total

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for test in (protects, pruning, marked, reset):
        print(test.__name__, test())

