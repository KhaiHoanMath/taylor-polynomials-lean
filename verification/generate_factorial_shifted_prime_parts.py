#!/usr/bin/env python3
"""Reproduce and independently verify the second-family finite certificates.

The generator uses only Python's standard library. Lean's soundness theorem
and ordinary kernel reduction verify every witness; Python is not trusted.
"""
from __future__ import annotations
import argparse
import functools
import hashlib
from math import gcd, isqrt
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / 'TaylorGalois' / 'FactorialShiftedPrimePartFinite.lean'
START, STOP, CHUNK = 50, 3126, 100

@functools.cache
def factors(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def prime(p: int) -> bool:
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

def make_rows() -> list:
    rows = []
    for n in range(START, STOP):
        lo, row = 5, []
        while lo <= min(299, n // 4):
            available: dict[int, int] = {}
            for j in range(lo):
                for p, r in factors(n - j).items():
                    if lo + 1 < p:
                        available[p] = max(r, available.get(p, 0))
            ws, value = [], 1
            for p in sorted(available, reverse=True):
                r = available[p]
                ws.append((p, r))
                value *= p ** r
                if n < 4 * value:
                    break
            assert n < 4 * value, (n, lo)
            hi = min(p for p, _ in ws) - 2
            assert lo <= hi
            rest = 1
            for p, r in reversed(ws):
                assert prime(p) and hi + 1 < p and n % (p ** r) < lo
                assert gcd(p ** r, rest) == 1
                rest *= p ** r
            row.append((hi, ws))
            lo = hi + 1
        rows.append(row)
    return rows

def source(rows: list) -> str:
    lines = ['import TaylorGalois.FactorialShiftedPrimePartChecker', '',
        '/-! # Finite prime-power certificates for the sharp second-family range',
        'Generated reproducibly by `verification/generate_factorial_shifted_prime_parts.py`.',
        'Every witness is checked using ordinary kernel reduction in bounded chunks. -/', '',
        'namespace TaylorGalois.Factorial.ShiftedPrimePartCertificate', '',
        'set_option Elab.async false', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 2400000', '']
    chunks = []
    for offset in range(0, len(rows), CHUNK):
        start = START + offset
        chunk = rows[offset:offset + CHUNK]
        chunks.append((start, len(chunk)))
        lines += [f'private def rows_{start} : List (List Interval) := [']
        for i, row in enumerate(chunk):
            entries = []
            for hi, ws in row:
                entries.append(f'({hi},[' + ','.join(f'({p},{r})' for p, r in ws) + '])')
            lines.append('  [' + ','.join(entries) + ']' + (',' if i + 1 < len(chunk) else ''))
        lines += [']', '', f'private theorem checked_{start} : rowsCheck {start} rows_{start}=true := by decide +kernel',
            f'private theorem length_{start} : rows_{start}.length={len(chunk)} := by decide +kernel', '']
    lines += ['theorem second_finite_prime_part {N k A : ℕ} (hN : 50 ≤ N) (hu : N < 3126)',
        '    (hk5 : 5 ≤ k) (hk300 : k < 300) (hkN : 4*k ≤ N) (hA : 0 < A)',
        '    (hAN : 4*A ≤ N)',
        '    (hlarge : ∀ p r, p.Prime → k+1 < p → p^r ∣ N.descFactorial k → p^r ∣ A) : False := by']
    for start, length in chunks[:-1]:
        lines += [f'  by_cases h{start} : N < {start + length}',
            f'  · exact rowsCheck_sound checked_{start} (by omega) (by rw [length_{start}]; omega)',
            '      hk5 hk300 hkN hA hAN hlarge']
    start, _ = chunks[-1]
    lines += [f'  exact rowsCheck_sound checked_{start} (by omega) (by rw [length_{start}]; omega)',
        '    hk5 hk300 hkN hA hAN hlarge', '', 'end TaylorGalois.Factorial.ShiftedPrimePartCertificate', '']
    return '\n'.join(lines)

def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='rewrite the generated Lean file')
    args = parser.parse_args()
    rows = make_rows()
    expected = source(rows).encode()
    if args.write:
        TARGET.write_bytes(expected)
    elif TARGET.read_bytes() != expected:
        raise SystemExit(f'FAIL: {TARGET.relative_to(ROOT)} differs from deterministic generation')
    print(f'PASS: {len(rows)} rows, {sum(map(len, rows))} interval certificates, '
          f'{sum(len(ws) for row in rows for _, ws in row)} prime-power witnesses')
    print('SHA256 ' + hashlib.sha256(expected).hexdigest())

if __name__ == '__main__':
    main()
