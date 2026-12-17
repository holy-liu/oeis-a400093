"""Independent integer-packing certificate for A400093. No imports from check.py.

Use B = 2^128. Multiply at x = B, then remove factors in reverse sorted
order. Every coefficient is at most 2^94, so digits cannot carry. A byte
slice, not a dynamic-programming update, extracts each coefficient.
"""
from hashlib import sha256
from itertools import accumulate

N = 4000
WIDTH = 16
BITS = 8 * WIDTH
B = 1 << BITS


def verify(test, where):
    if not test:
        raise ValueError(where)


def digit(u, k):
    return (u >> (BITS * k)) % B


def digits(u):
    buf = (u & ((1 << (BITS * (N + 1))) - 1)).to_bytes(WIDTH * (N + 1), 'little')
    return [int.from_bytes(buf[i:i + WIDTH], 'little') for i in range(0, len(buf), WIDTH)]


def remove(u, w):
    # Compute u / (1 + B^w) by multiplying the exact geometric inverse
    # modulo B^(N+1). The intermediate value may be negative.
    s = w
    u -= u << (BITS * s)
    s *= 2
    while s <= N:
        u += u << (BITS * s)
        s *= 2
    return u & ((1 << (BITS * (N + 1))) - 1)


def audit():
    weights = []
    a = {}
    packed = 1
    modulus = 1 << (BITS * (N + 1))
    for k in range(1, N + 1):
        w = k if k < 4 else digit(packed, k)
        a[k] = w
        verify(w > 0 and (k < 8 or w > k), k)
        if w <= N:
            weights.append(w)
            verify(len(weights) < BITS, 'no-carry bound')
            packed = (packed + (packed << (BITS * w))) & (modulus - 1)
    verify(a[78] == 1972 and 2 * 21**8 < 3 * 20**8, 'constants')
    verify(all(a[i] >= 2 * i for i in range(200, N + 1)), 'doubled diagonal')
    verify(all(20 * a[k+1] <= 21 * a[k] for k in range(78, N)), 'ratio')
    p = digits(packed)
    verify(all(115 * v >= (-230 if t < 200 else 230 * t) for t,v in enumerate(p)), 'unsigned full')
    verify(p[8:] == [a[k] for k in range(8, N + 1)], 'diagonal')
    margins = [21 * x - 20 * y for x, y in zip([0] + p, p)]
    verify(min(margins) >= -230, 'small residual')
    verify(all(margins[i] >= 230 * i for i in range(200, N + 1)), 'large residual')
    for w in sorted(weights, reverse=True):
        verify(min(p[79:]) >= 0, ('unsigned prefix', w))
        verify(all(21 * u >= 20 * v for u, v in zip(p[78:], p[79:])), w)
        before = packed
        packed = remove(before, w)
        verify((packed + (packed << (BITS * w))) & (modulus - 1) == before, 'division')
        p = digits(packed)
    verify(packed == 1, 'empty prefix')
    totals = list(accumulate(a[k] for k in range(1, 79)))
    verify(a[1] == 1 and totals[-1] == 37227, 'initial total')
    verify(all(a[k] <= totals[k - 2] + 1 for k in range(2, 79)), 'reserve')
    print('PASS - packed integer products and reverse factor removal')
    print('active factors, sum of first 78, largest possible coefficient bound:',
          len(weights), totals[-1], 2**len(weights))
    print('SHA256 of comma-separated a(1)..a(4000):',
          sha256(','.join(str(a[i]) for i in range(1, N + 1)).encode('ascii')).hexdigest())


if __name__ == '__main__':
    audit()
