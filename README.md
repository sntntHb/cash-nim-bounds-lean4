# Cash Nim: Sharp Universal Minimax Bounds and Exact Infinite Families in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4809](https://img.shields.io/badge/unsolved--science-PR_%234809-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4809)
[![Verify Lean 4](https://github.com/sntntHb/cash-nim-bounds-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/cash-nim-bounds-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076091.svg)](https://doi.org/10.5281/zenodo.25076091)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) first-principles resolution of universal sharp minimax bounds (for all pile counts $k$ and coin totals $n$) and three exact infinite-family solutions for **Problem 10 (Cash Nim, M. Albert and R. J. Nowakowski)** from Erik D. Demaine, Rudolf Fleischer, Aviezri S. Fraenkel, and Richard J. Nowakowski, *Appendix B: Open problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory*, *Theoretical Computer Science*, Vol. 313, Issue 3, 2004, pp. 539–543 (`FORM-20794`).

## Main Results

For an arbitrary $k$-pile Cash Nim position $H = [a_1, \dots, a_k]$ with total coins $n = \sum H$, Winner's minimax coins $W(H)$, and Loser's guaranteed payoff $V(H) = n - W(H)$ (after proving Bouton's Theorem from first principles):

1. **Universal Half-Coin Lower Bound (`cashW_le_half_sum`, `cashV_ge_half_sum`):** For every $\mathcal{P}$-position ($\bigoplus H = 0$), $2 W(H) \le n$ and $n \le 2 V(H)$.
2. **Exact Solution for All Paired $\mathcal{P}$-Positions (`cashW_paired`, `cashV_paired`):** For every list $L$, $W(\mathrm{pairedHeaps}(L)) = V(\mathrm{pairedHeaps}(L)) = \sum L$ (proving sharpness of Theorem 1).
3. **Universal Sharp Exponential Bound / Logarithmic Winner Floor (`heapSum_le_pow_cashW_P`, `heapSum_le_pow_cashW_N`):** For arbitrary $k$ and all $n$:

$$
n + 2 \le 2^{W(H) + 1} \quad (\text{for }\mathcal{P}\text{-positions}), \qquad n + 1 \le 2^{W(H)} \quad (\text{for }\mathcal{N}\text{-positions}),
$$

equivalently $V(H) \le n + 1 - \lceil \log_2(n + 2) \rceil$ for $\mathcal{P}$-positions and $V(H) \le n - \lceil \log_2(n + 1) \rceil$ for $\mathcal{N}$-positions.

4. **Exact Solution for Extremal Power-of-2 Families (`cashW_extremalP`, `cashV_extremalP`, `cashW_extremalN`, `cashV_extremalN`):** Proves tightness of Theorem 3 for all $w$: $W([2^w - 1, 2^{w-1}, \dots, 1]) = w$ and $W([2^{w-1}, \dots, 1]) = w$.
5. **Exact Closed-Form for the Infinite 3-Pile Family (`cashW_three_one`, `cashV_three_one`):** For all $k \in \mathbb{N}$, $W([1, 2k, 2k+1]) = k + 1$ and $V([1, 2k, 2k+1]) = 3k + 1$.

*Scope note:* Completely disjoint from open PR `#2391` on `Okidoki9903/unsolved-science` (which targets Problem 6 on Dreidel).

## Files

- [`CashNim.lean`](CashNim.lean) — 1,348-line standalone pure Lean 4 (`Init`-only) formalization (all 12 main theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier exhaustively checking all 182 $\mathcal{P}$-positions and 1,415 $\mathcal{N}$-positions with $n \le 18$, plus Albert & Nowakowski's example `(15, 12, 3)`.
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean CashNim.lean
python3 verify_all.py
```
