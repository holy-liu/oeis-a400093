"""Finite part of the proof for A400093. Python 3.8+, standard library.

Run with `python check.py`. All checks are unconditional, even under -O.
The extended test is optional and is not part of the proof.
"""
from argparse import ArgumentParser
from hashlib import sha256

N = 4000
C = 230


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def include(p, weight):
    # Descending order prevents using the same index twice.
    for t in range(len(p) - 1, weight - 1, -1):
        p[t] += p[t - weight]


def compute(limit):
    p = [1] + [0] * limit
    a = [0]
    for i in range(1, limit + 1):
        w = i if i <= 3 else p[i]
        require(w > 0, ("weight", i, w))
        a.append(w)
        # A skipped factor cannot affect coefficients through limit.
        # Continue evaluating later indices even if one weight exceeds limit.
        if w <= limit:
            include(p, w)
    return a, p


def certificate():
    a, p = compute(N)
    require(a[78] == 1972 and 2 * 21**8 < 3 * 20**8, "crossing constants")
    require(a[1:8] == [1, 2, 3, 1, 2, 5, 6], "start")
    require(sum(a[1:79]) == 37227, "reserve total")
    for k in range(1, 79):
        require(a[k] <= 1 + sum(a[1:k]), ("reserve", k))
    for i in range(8, N + 1):
        require(a[i] > i and p[i] == a[i], ("diagonal", i))
        if i >= 79:
            require(20 * a[i] <= 21 * a[i - 1], ("ratio", i))
        if i >= 200:
            require(a[i] >= 2 * i, ("doubled diagonal", i))
    d = [-20] + [21 * p[t - 1] - 20 * p[t] for t in range(1, N + 1)]
    for t in range(N + 1):
        require(115 * p[t] >= (-230 if t < 200 else 230 * t), ("unsigned full", t))
        require(d[t] >= -C, ("global floor", t, d[t]))
        if t >= 200:
            require(d[t] >= C * t, ("linear margin", t, d[t]))
    # Smallest weights first. Distinct indices with the same weight are retained.
    b = sorted(w for w in a[1:] if w <= N)
    q = [1] + [0] * N
    for j, w in enumerate(b, 1):
        include(q, w)
        for t in range(79, N + 1):
            require(115 * q[t] >= 0, ("unsigned prefix", j, t))
            require(21 * q[t - 1] >= 20 * q[t], ("prefix", j, t))
    require(p == q, "permutation invariance")
    print("PASS - exact finite certificate through", N)
    print("factors, last active weight, a(78), a(4000):", len(b), b[-1], a[78], a[N])
    print("min D, min(D(t) - 230t) for t >= 200:", min(d),
          min(d[t] - C * t for t in range(200, N + 1)))
    print("prefix inequalities checked (excluding empty prefix):", len(b) * (N - 78))
    print("SHA256 of comma-separated a(1)..a(4000):",
          sha256(",".join(map(str, a[1:])).encode("ascii")).hexdigest())


def stress(limit):
    require(limit >= N, "limit must be at least 4000")
    a, p = compute(limit)
    for i in range(8, limit + 1):
        require(a[i] > i and p[i] == a[i], ("extended diagonal", i))
        if i >= 200:
            require(21 * p[i - 1] - 20 * p[i] >= C * i, ("extended margin", i))
    print("Extended check passed through", limit, "with a(limit) =", a[-1])
    print("Count of failures of strict increase for 15 <= i < limit (experiment only):",
          sum(a[i] >= a[i + 1] for i in range(15, limit)))


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("--extend", type=int, help="run an optional larger test")
    args = cli.parse_args()
    certificate()
    if args.extend is not None:
        stress(args.extend)
