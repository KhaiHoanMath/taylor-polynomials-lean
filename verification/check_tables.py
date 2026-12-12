"""Independent checks of finite data in sections 4 and 5. Python 3.10+.

Polynomials are stored in ascending degree. The finite-field checks use
only integer arithmetic. They do not import a computer algebra library.
"""
from math import comb, gcd, isqrt


def check(ok, description):
    if not ok:
        raise ValueError(description)


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def trim(f, p):
    f = [a % p for a in f]
    while f and f[-1] == 0:
        f.pop()
    return f


def quotient_remainder(a, b, p):
    a, b = trim(a, p), trim(b, p)
    inv = pow(b[-1], -1, p)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        k = len(a) - len(b)
        q[k] = a[-1] * inv % p
        for j, v in enumerate(b):
            a[j + k] -= v * q[k]
        a = trim(a, p)
    return q, a


def poly_gcd(a, b, p):
    while b:
        a, b = b, quotient_remainder(a, b, p)[1]
    return a


def mulmod(a, b, f, p):
    c = [0] * (len(a) + len(b))
    for j, v in enumerate(a):
        for k, w in enumerate(b):
            c[j + k] += v * w
    return quotient_remainder(c, f, p)[1]


def frobenius(a, f, p):
    result, k = [1], p
    while k:
        if k % 2:
            result = mulmod(result, a, f, p)
        a = mulmod(a, a, f, p)
        k //= 2
    return result


def degrees(f, p):
    """Recover multiplicities from deg gcd(f,X^(p^d)-X) by divisor inversion."""
    check(prime(p), ("not prime", p))
    n = len(f) - 1
    f = trim(f, p)
    check(len(f) == n + 1, ("degree drop", n, p))
    df = trim([i * f[i] for i in range(1, n + 1)], p)
    check(len(poly_gcd(f, df, p)) == 1, ("repeated root", n, p))
    x = [0, 1]
    result = []
    for d in range(1, n + 1):
        x = frobenius(x, f, p)
        diff = x + [0, 0]
        diff[1] -= 1
        count = len(poly_gcd(f, trim(diff, p), p)) - 1
        count -= sum(t for t in result if d % t == 0)
        check(count >= 0 and count % d == 0, ("degree inversion", n, p, d))
        result.extend([d] * (count // d))
        if sum(result) == n:
            return tuple(result)
    raise ArithmeticError((n, p, "incomplete factorization"))


def determinant(a):
    """Bareiss elimination over the integers."""
    a = [row[:] for row in a]
    sign, prev = 1, 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            i = next((i for i in range(k + 1, len(a)) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign *= -1
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                t = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], r = divmod(t, prev)
                check(r == 0, "nonintegral Bareiss step")
        prev = a[k][k]
    return sign * a[-1][-1]


def discriminant(f):
    n = len(f) - 1
    df = [i * f[i] for i in range(1, n + 1)]
    mat = []
    for g, m in [(f, n - 1), (df, n)]:
        for i in range(m):
            mat.append([0] * i + g[::-1] + [0] * (m - i - 1))
    num = (-1)**(n * (n - 1) // 2) * determinant(mat)
    check(num % f[-1] == 0, "nonintegral discriminant")
    return num // f[-1]


def catalan(n):
    return [comb(2 * i, i) // (i + 1) for i in range(n + 1)]


# Numerical data from the paper, listed in increasing degree.
SMALL = [
    (3, 5, 5, (1, 2)),
    (4, 2, 7, (1, 1, 2)),
    (5, 3, 53, (2, 3)),
    (6, 5, 19, (1, 2, 3)),
    (7, 23, 53, (2, 5)),
    (8, 47, 29, (1, 1, 1, 2, 3)),
    (9, 41, 23, (1, 1, 2, 5)),
    (10, 61, 7, (1, 2, 7)),
    (11, 37, 7, (1, 1, 2, 7)),
    (12, 103, 37, (2, 5, 5)),
    (13, 53, 37, (1, 1, 1, 1, 2, 7)),
    (14, 53, 37, (1, 2, 11)),
    (15, 47, 107, (1, 2, 3, 9)),
    (16, 211, 127, (1, 2, 13)),
    (17, 53, 7, (1, 2, 3, 11)),
    (18, 53, 7, (1, 1, 2, 3, 11)),
    (19, 59, 13, (1, 2, 3, 13)),
    (20, 191, 13, (1, 1, 2, 3, 13)),
    (21, 73, 7, (1, 2, 9, 9)),
    (22, 139, 59, (1, 2, 5, 7, 7)),
    (23, 83, 97, (1, 1, 2, 5, 7, 7)),
    (24, 73, 79, (2, 7, 15)),
    (25, 127, 83, (1, 1, 2, 21)),
    (26, 13, 59, (1, 1, 1, 2, 21)),
    (27, 421, 5, (1, 2, 3, 21)),
    (28, 281, 5, (1, 1, 2, 3, 21)),
    (29, 97, 13, (1, 1, 2, 25)),
    (30, 379, 179, (2, 9, 19)),
    (31, 113, 149, (2, 29)),
    (32, 311, 97, (1, 2, 29)),
]

PACKETS = [
    (33, 39, (41, 43)),
    (40, 45, (47, 53)),
    (46, 57, (59, 61)),
    (55, 69, (71, 73)),
    (67, 81, (83, 89)),
    (82, 105, (107, 109)),
    (105, 135, (137, 139)),
    (136, 177, (179, 181)),
    (172, 225, (227, 229)),
    (220, 281, (283, 293)),
    (280, 357, (359, 373)),
    (348, 459, (461, 463)),
    (451, 597, (599, 601)),
    (598, 785, (787, 797)),
    (775, 1029, (1031, 1033)),
    (1030, 1365, (1367, 1373)),
    (1359, 1787, (1789, 1811)),
    (1788, 2379, (2381, 2383)),
    (2377, 3165, (3167, 3169)),
    (3165, 4215, (4217, 4219)),
    (4194, 5571, (5573, 5591)),
    (5514, 7347, (7349, 7351)),
    (7344, 9779, (9781, 9787, 9791)),
    (9757, 13005, (13007, 13009)),
    (13000, 17325, (17327, 17333)),
]

INERTIA = {
    7: (5,), 11: (7, 9), 13: (8, 10), 19: (11, 13, 15, 17), 17: (12, 14),
    23: (19, 21), 29: (16, 18, 20, 22, 24, 26), 31: (23, 25, 27, 29),
    37: (28, 30, 32), 43: (31,),
}


def central_reductions(source):
    """Recompute each central witness without using its inverse certificate."""
    import re
    matches = re.findall(r"Cert\.check_sound (\d+) (\d+)", source.read_text())
    pairs = [(int(n), int(p)) for n, p in matches]
    exceptions = {2 * k * (k + 1) for k in range(1, 4)}
    check([n for n, _ in pairs] == sorted(set(range(2, 33)) - exceptions),
          "central witness coverage")
    for n, p in pairs:
        f = [comb(2*j, j) for j in range(n+1)][::-1]
        check(degrees(f, p) == (n,), ("central full cycle", n, p))
    print(f"{len(pairs)} central full-cycle witnesses checked by polynomial gcd.")


def character_weights(source):
    """Independent evaluations of the finite step-function inequalities."""
    import ast
    coeffs = (1, 2, 5, -7, 10, 11, -13, -14, 17, -19, 22, 23, -26)
    for t in range(2000):
        bias = sum((1 if j > 0 else -1) * (t // abs(j) % 3 == 1)
                   for j in coeffs)
        check(abs(bias - (t > 0)) <= sum(t >= j for j in (29, 38, 59, 380)),
              ("mod 3 error", t))
    check(max(sum(j > 0 for j in coeffs) - 1, 1 + sum(j < 0 for j in coeffs)) <= 7,
          "mod 3 tail")
    items = ast.literal_eval(source.read_text().split("def weights : List Item :=")[1]
                             .split("theorem weights_valid")[0].strip())
    check(len(items) == 28 and sum(k for k, *_ in items) == 62, "weight totals")
    check(all(k > 0 and j > 0 and 1 <= a <= 4 and 1 <= b <= 4
              for k, j, a, b in items), "weight domains")

    def slope(t):
        return t - t//2 - t//3 - t//5 + t//30

    for r in range(1, 5):
        cost = sum(k for k, _, a, b in items if r*b % 5 < r*a % 5)
        check(cost <= 32, ("mod 5 tail", r))
        for t in range(150):
            score = sum(k * ((r*a % 5 <= t//j % 5) - (r*b % 5 <= t//j % 5))
                        for k, j, a, b in items)
            fee = 2*(t >= 10) + (t >= 14) + 7*(t >= 23)
            reward = 8*(t == 1 and r == 1)
            check(2*slope(t) <= 2*slope(t//2)+score+fee+reward,
                  ("mod 5 error", r, t))
    print("2,000 mod-3 and 600 mod-5 quotient tests and the two tail bounds passed.")


def run():
    from pathlib import Path
    src = Path(__file__).resolve().parent.parent / "TaylorGalois"
    central_reductions(src / "CatFrobWitness.lean")
    character_weights(src / "SekiBiasCert.lean")
    check([n for n, *_ in SMALL] == list(range(3, 33)), "small cases")
    for n, p, q, shape in SMALL:
        f = catalan(n)[::-1]
        check(degrees(f, p) == (1, n - 1), ("first type", n, p))
        check(degrees(f, q) == shape, ("second type", n, q))
        check([d for d in shape if d % 2 == 0] == [2], ("parity", n, q))
    print("60 Catalan squarefree reduction checks passed.")
    end = 32
    for lo, hi, ps in PACKETS:
        check(lo <= end + 1 <= hi, ("gap", lo, hi))
        check(all(prime(p) and hi + 1 < p and 3*p <= 4*lo for p in ps), ps)
        check(gcd(*((p - 1)//2 for p in ps)) == 1, ("gcd", ps))
        check({p % 4 for p in ps} == {1, 3}, ("residues", ps))
        end = hi
    check(end == 17325 and len(PACKETS) == 25, "packet coverage")
    print("25 Catalan packets cover degrees 33 through 17325.")
    for n, delta, p in [(2, -7, 7), (3, -543, 181), (4, 533489, 4409),
                        (6, -1318026434480736, 181)]:
        check(discriminant(catalan(n)) == delta, ("discriminant", n))
        check(prime(p) and p > n and delta % p == 0 and delta % (p*p) != 0, n)
    covered = set()
    for p, ns in INERTIA.items():
        for n in ns:
            check(prime(p) and n+1 < p < 2*n and (2*n+1-p) % 4 == 0, (n, p))
            covered.add(n)
    check(covered == {5} | set(range(7, 33)), "coverage of inertia list")
    print("Four exact discriminants and all listed inertia primes passed.")
    check(degrees([comb(2*j, j) for j in range(7)], 5) == (1, 2, 3), "central degree six")
    check(degrees([pow(2*j + 1, -1, 17) for j in range(7)], 17) == (1, 2, 3), "half degree six")
    print("Both degree-six factorizations have type (1, 2, 3).")
    check(degrees([comb(2*j, j) for j in range(11)][::-1], 29) == (1, 2, 7),
          "central degree ten")
    print("The degree-ten reciprocal has type (1, 2, 7) modulo 29.")


if __name__ == "__main__":
    run()
