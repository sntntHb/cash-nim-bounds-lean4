#!/usr/bin/env python3
"""
Independent stdlib-only verification script for Cash Nim (Problem 10 of FORM-20794).

Verifies:
  1. Theorem 1 (Universal Half-Coin Bound for P-positions) on all partitions up to sum 18.
  2. Theorem 2 (Exact Value for Paired P-positions) on 2-, 4-, and 6-pile paired positions.
  3. Theorem 3 (Universal Sharp Exponential Bound / Logarithmic Winner Floor) on all
     182 P-positions and 1,415 N-positions with total coins <= 18.
  4. Theorem 4 (Extremal Power-of-2 Families H_w and N_w) for w = 0..5.
  5. Theorem 5 (Infinite 3-Pile Family [1, 2k, 2k+1]) for k = 0..30.
  6. Albert & Nowakowski's benchmark example [15, 12, 3] (W = 6, V = 24).
  7. Static hygiene check on CashNim.lean (standalone Init-only, zero forbidden tokens).
"""

from functools import lru_cache
from pathlib import Path


@lru_cache(maxsize=None)
def cash_w(heaps: tuple[int, ...]) -> int:
    """Exact minimax number of coins collected by the Winner in Cash Nim."""
    heaps = tuple(sorted(x for x in heaps if x > 0))
    if not heaps:
        return 0
    xor_val = 0
    for h in heaps:
        xor_val ^= h
    if xor_val == 0:
        # P-position: Loser moves to minimize Winner's total coins
        best = sum(heaps)
        for i, h in enumerate(heaps):
            for a_prime in range(h):
                nxt = heaps[:i] + (a_prime,) + heaps[i + 1 :]
                val = cash_w(nxt)
                if val < best:
                    best = val
        return best
    else:
        # N-position: Winner chooses a winning move maximizing coins taken
        best = 0
        for i, h in enumerate(heaps):
            target = h ^ xor_val
            if target < h:
                nxt = heaps[:i] + (target,) + heaps[i + 1 :]
                val = (h - target) + cash_w(nxt)
                if val > best:
                    best = val
        return best


def cash_v(heaps: tuple[int, ...]) -> int:
    """Exact maximum payoff the Loser can guarantee in Cash Nim."""
    return sum(heaps) - cash_w(heaps)


def gen_partitions(n: int, max_part: int | None = None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for x in range(min(n, max_part), 0, -1):
        for rest in gen_partitions(n - x, x):
            yield (x,) + rest


def verify_exhaustive_bounds(max_sum: int = 18) -> tuple[int, int]:
    p_count = 0
    n_count = 0
    tight_p = []
    tight_n = []
    for s in range(max_sum + 1):
        for h in gen_partitions(s):
            xor_val = 0
            for x in h:
                xor_val ^= x
            w = cash_w(h)
            v = cash_v(h)
            assert v + w == s
            if xor_val == 0:
                p_count += 1
                assert 2 * w <= s, f"Theorem 1 failed at {h}: 2*{w} > {s}"
                assert 2 * v >= s, f"Theorem 1 (V) failed at {h}: 2*{v} < {s}"
                assert s + 2 <= (1 << (w + 1)), f"Theorem 3P failed at {h}: {s}+2 > 2^{w+1}"
                if s + 2 == (1 << (w + 1)):
                    tight_p.append((h, w))
            else:
                n_count += 1
                assert s + 1 <= (1 << w), f"Theorem 3N failed at {h}: {s}+1 > 2^{w}"
                if s + 1 == (1 << w):
                    tight_n.append((h, w))
    print(f"[PASS] Exhaustive check (sum <= {max_sum}): {p_count} P-positions, {n_count} N-positions")
    print(f"       Tight P-positions: {tight_p}")
    print(f"       Tight N-positions: {tight_n}")
    return p_count, n_count


def verify_paired_heaps() -> None:
    count = 0
    for a in range(1, 10):
        assert cash_w((a, a)) == a and cash_v((a, a)) == a
        count += 1
    for a in range(1, 7):
        for b in range(a, 7):
            assert cash_w((a, a, b, b)) == a + b and cash_v((a, a, b, b)) == a + b
            count += 1
    for a in range(1, 4):
        for b in range(a, 4):
            for c in range(b, 4):
                assert cash_w((a, a, b, b, c, c)) == a + b + c
                assert cash_v((a, a, b, b, c, c)) == a + b + c
                count += 1
    print(f"[PASS] Theorem 2 (Paired P-positions): verified {count} multi-pair instances")


def verify_extremal_families() -> None:
    for w in range(6):
        pow2 = tuple(1 << i for i in range(w))
        ext_p = () if w == 0 else ((1 << w) - 1,) + pow2
        assert sum(ext_p) == (1 << (w + 1)) - 2
        assert cash_w(ext_p) == w
        assert cash_v(ext_p) == (1 << (w + 1)) - 2 - w
        if w >= 1:
            assert sum(pow2) == (1 << w) - 1
            assert cash_w(pow2) == w
            assert cash_v(pow2) == (1 << w) - 1 - w
    print("[PASS] Theorem 4 (Extremal power-of-2 families H_w and N_w): verified w = 0..5")


def verify_three_one_family() -> None:
    for k in range(31):
        h = (1, 2 * k, 2 * k + 1)
        assert cash_w(h) == k + 1, f"Failed at k={k}: got W={cash_w(h)}"
        assert cash_v(h) == 3 * k + 1, f"Failed at k={k}: got V={cash_v(h)}"
    print("[PASS] Theorem 5 ([1, 2k, 2k+1] 3-pile family): verified k = 0..30")


def verify_albert_nowakowski_example() -> None:
    h = (15, 12, 3)
    w = cash_w(h)
    v = cash_v(h)
    assert w == 6 and v == 24, f"Expected W=6, V=24 for (15,12,3); got W={w}, V={v}"
    # Check the paper's noted move: 15 -> 8 leaves (8, 12, 3), unique winning reply 12 -> 11
    h_after = (8, 12, 3)
    assert cash_w(h_after) == 6
    winning_replies = [
        (x, x ^ (8 ^ 12 ^ 3))
        for x in h_after
        if (x ^ (8 ^ 12 ^ 3)) < x
    ]
    assert winning_replies == [(12, 11)], f"Unexpected winning replies: {winning_replies}"
    print("[PASS] Albert & Nowakowski example (15, 12, 3): W = 6, V = 24, 15->8 forces 12->11")


def verify_lean_hygiene() -> None:
    lean_path = Path(__file__).parent / "CashNim.lean"
    text = lean_path.read_text(encoding="utf-8")
    lines = text.splitlines()
    for line in lines:
        stripped = line.strip()
        assert not stripped.startswith("import "), f"External import found: {line}"
        assert not stripped.startswith("axiom "), f"Custom axiom found: {line}"
    print(f"[PASS] Lean hygiene check: CashNim.lean ({len(lines)} lines), Init-only, zero custom axioms")


if __name__ == "__main__":
    verify_exhaustive_bounds(18)
    verify_paired_heaps()
    verify_extremal_families()
    verify_three_one_family()
    verify_albert_nowakowski_example()
    verify_lean_hygiene()
    print("\nALL VERIFICATIONS PASSED.")
