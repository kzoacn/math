"""Finite checks for the proposed CM reduction. Run with Python 3.10+."""

# Copyright (c) 2026 Panu Horsmalahti. MIT license, see LICENSE.

from functools import cache
from itertools import product

from check_net import addv, cross, factory, scale


def ward_evaluator(W, p):
    """Use direct determinants only on bounded indices."""
    e = (1, 0, 0, 0)

    @cache
    def evaluate(v):
        if max(map(abs, v)) <= 6:
            return W(v)
        b = tuple(x % 2 for x in v)
        if W(b) == 0:
            b = addv(b, scale(2, e))
        u, w = (tuple(x // 2 for x in t) for t in cross(v, b))

        def neighbors(t):
            a, c = cross(t, e)
            return evaluate(a) * evaluate(c)

        numerator = neighbors(u) * evaluate(w)**2 - neighbors(w) * evaluate(u)**2
        return numerator * pow(W(b), -1, p) % p

    return evaluate


def multiplier(W, columns, p):
    """Quadratic change-of-columns multiplier for an admissible image."""
    bases = [W(t) for t in columns]
    pairs = {(i, j): W(addv(columns[i], columns[j]))
             for j in range(len(columns)) for i in range(j)}
    assert all(bases) and all(pairs.values())

    def value(z):
        factor = 1
        for base, t in zip(bases, z):
            factor = factor * pow(base, 2*t*t - t*sum(z), p) % p
        for (i, j), base in pairs.items():
            factor = factor * pow(base, z[i]*z[j], p) % p
        return factor

    return value


def mixed_sign(W, C):
    # F_229, J(x,y)=(-y,x) on each pair. The two steps are -3I and +15J.
    p, beta = 229, 107
    e, f = (1, 0, 0, 0), (0, 1, 0, 0)
    J = [f, scale(-1, e), (0, 0, 0, 1), (0, 0, -1, 0)]
    endpoint = addv(scale(-3, e), scale(15, f))
    assert W(endpoint) == 0 and W(e) == 1
    w = scale(15, e)
    mj = multiplier(W, J, p)(w) * pow(beta, 1 - 15**2, p) % p
    quotient = C(3, scale(5, e)) * C(5, e) % p
    assert mj * quotient % p == W(scale(15, f))
    first = C(3, e) * W(scale(-1, e)) * W(addv(endpoint, e))**2
    second = mj * quotient * W(addv(endpoint, scale(-1, e)))
    assert (-first + second) % p == 0
    assert (first + second) % p == 186


def check(p, a, b, P, phi):
    points, net, mul, _ = factory(p, 0, 0, 0, a, b)
    Q = mul(2, P)
    bases = [P, phi(P), Q, phi(Q)]
    assert all(T in points and mul(13, T) is None for T in bases)
    point, W, _, C = net(bases)
    evaluate = ward_evaluator(W, p)
    e = (1, 0, 0, 0)
    if p == 229:
        assert W((0, 1, 1, 1)) == 0  # nonzero parity requiring the second choice
        mixed_sign(W, C)
    for parity in product(range(2), repeat=4):
        for k in (-16, 16):
            v = addv(parity, scale(k, e))
            assert evaluate(v) == W(v)
    for i in range(13):
        v = (2**80 + i, -3**27, -1, 7)
        # Only the group-law oracle may reduce indices by the point orders.
        assert (evaluate(v) == 0) == (point(tuple(t % 13 for t in v)) is None)

    raw = [e, e, (0, 0, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    columns, images, shifts = [], [], []
    for j, t in enumerate(raw, 1):
        for k in range(2*j):
            u = addv(t, scale(k, e))
            T = point(u)
            if T and all(T[0] != prev[0] for prev in images):
                columns.append(u)
                images.append(T)
                shifts.append(k)
                break
        else:
            raise AssertionError("no admissible shift")

    def combine(cols, digits):
        return tuple(sum(t*v for t, v in zip(row, digits)) for row in zip(*cols))

    factor = multiplier(evaluate, columns, p)
    _, new_W, _, new_C = net(images)
    hits = 0
    for x in product((-1, 0, 1), repeat=len(raw)):
        z = (x[0] - sum(k*t for k, t in zip(shifts, x)),) + x[1:]
        v = combine(raw, x)
        assert v == combine(columns, z)
        assert evaluate(v) == factor(z) * new_W(z) % p
        for m in (3, 5):
            assert C(m, v) == pow(factor(z), m*m-1, p) * new_C(m, z) % p
        hits += point(v) is None
    assert 1 < hits < 243
    print(f"p={p}: 32 determinant comparisons, 13 large indices, 243 column tests ({hits} hits)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check(229, 7, 0, (3, 55), lambda P: (-P[0] % 229, 107*P[1] % 229))
    check(43, 0, 2, (4, 18), lambda P: (6*P[0] % 43, P[1]))
