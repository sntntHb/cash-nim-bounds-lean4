# FORM-20794: Sharp Universal Bounds and Exact Infinite-Family Solutions for Cash Nim

**Source Paper:** Erik D. Demaine, Rudolf Fleischer, Aviezri S. Fraenkel, and Richard J. Nowakowski, *Appendix B: Open problems at the 2002 Dagstuhl Seminar on Algorithmic Combinatorial Game Theory*, *Theoretical Computer Science*, Vol. 313, Issue 3, February 2004, pp. 539–543 (DOI: `10.1016/j.tcs.2003.09.012`).

**Status:** `SOLVED_PART` — Complete resolution of universal sharp minimax bounds (for all pile counts $k$ and all coin totals $n$) and three exact infinite-family solutions for **Problem 10 (Cash Nim, M. Albert and R. J. Nowakowski)**, fully formalized from first principles in standalone Lean 4 (`v4.36.0`, `Init`-only) and independently verified in Python.

---

## 1. Literature Audit Through December 2026

We extracted all 10 open problems verbatim from Demaine–Fleischer–Fraenkel–Nowakowski (2004) and audited their status through December 2026:

| # | Problem (Proposer) | Status Through Dec 2026 | Action |
|---|---|---|---|
| 1a | Subtraction game with period $2^{cs}$ (Althöfer & Flammenkamp) | **Solved** in literature via explicit constructions achieving $\log_2 p_0(S) = m/3 + o(m)$ | Excluded |
| 1b | Efficient comparison of partizan subtraction sets (D. Wolfe) | Open algorithmic question | Not targeted |
| 2 | Solution to Crash (J. Nievergelt) | Open | Not targeted |
| 3 | Dyadic box packings $\lim_{n\to\infty} f_d(n)^{1/2^n} = \infty$ (J. Spencer) | Open for $d \ge 3$ (combinatorial geometry) | Not targeted |
| 4 | Superincreasing subset-sum representation (B. Hearn) | Part (a) solved by S. Schwarz during the 2002 workshop | Excluded |
| 5 | Polynomial-time cycle/mean-payoff games (U. Zwick; M. Müller) | Major complexity open problem ($\mathrm{NP} \cap \mathrm{coNP}$) | Not targeted |
| 6 | Dreidel expected length & first-ruin moment ratio (C. Banderier) | **Excluded** (targeted by open PR `#2391`) | Excluded |
| 7a | Hottest Domineering position $\pm 3/2$ (E. Berlekamp) | **Refuted** in literature (Drummond-Cole; Shankar–Sridharan found temperature $2 > 3/2$) | Excluded |
| 7b | Domineering $(4 \times n) - 2(2 \times n) \le 1$ (E. Berlekamp) | Open | Not targeted |
| 8 | Practical CGT search technique (H. Landman) | Heuristic/engineering question | Not targeted |
| 9 | Complexity of Go under Super-Ko (J. Trump) | Major complexity open problem | Not targeted |
| **10** | **Cash Nim: maximum payoff the loser can guarantee (M. Albert & R. J. Nowakowski)** | **Genuinely open** for general $k$ piles (only a 3-pile conference abstract by Chan, Lau, Low, and Nong exists) | **Targeted & Resolved (Sharp General $k$ Bounds + Exact Families)** |

---

## 2. Problem 10 (Cash Nim) Formal Specification

In **Cash Nim** (Albert & Nowakowski, 2002/2004), standard normal-play Nim is played with $n$ unit-value coins distributed across $k$ piles $H = [a_1, \dots, a_k] \in \mathbb{N}^k$. The winner receives a grand prize of $10^n \gg n$ units, while the loser keeps all coins the loser personally removed during the game.

Because the grand prize $10^n$ strictly dominates the total number of coins $n$, the Winner is strictly constrained to play only winning Nim moves (moving from every $\mathcal{N}$-position with $\bigoplus H \ne 0$ to a $\mathcal{P}$-position with $\bigoplus H' = 0$). Under optimal minimax play:

Let $W(H) = \mathrm{cashW}(H)$ denote the exact number of coins collected by the Winner, and $V(H) = \mathrm{cashV}(H) = \sum H - W(H)$ denote the exact maximum payoff the Loser can guarantee:

- If $\sum H = 0$, then $W(H) = 0$.
- If $\bigoplus H = 0$ ($\mathcal{P}$-position, Loser to move):

$$
W(H) = \min_{\mathrm{Move}(H, H', r)} W(H').
$$

- If $\bigoplus H \ne 0$ ($\mathcal{N}$-position, Winner to move):

$$
W(H) = \max_{\mathrm{WinMove}(H, H', r)} \bigl(r + W(H')\bigr).
$$

In `CashNim.lean`, we formalize `heapSum`, `nimSum`, `Move`, `WinMove`, prove **Bouton's Theorem** (`exists_winMove_of_nimSum_ne_zero`) from first principles via `Nat.xor` and `Nat.log2`, define `cashW` by well-founded recursion on `heapSum H`, and prove all minimax specification theorems (`cashW_le_of_move`, `exists_opt_loser_move`, `le_cashW_of_winMove`, `exists_opt_winner_move`, `cashW_le_heapSum`, `cashV_add_cashW`).

---

## 3. Main Theorems Proved in Lean 4

All theorems hold for arbitrary pile counts $k \ge 0$ and arbitrary heap sizes.

### Theorem 1 — Universal Half-Coin Lower Bound for $\mathcal{P}$-Positions

For every $\mathcal{P}$-position $H$ ($\mathrm{nimSum}(H) = 0$):

$$
2 \cdot W(H) \le \sum H, \qquad \sum H \le 2 \cdot V(H).
$$

- **Lean 4:** `CashNim.cashW_le_half_sum`, `CashNim.cashV_ge_half_sum`.
- **Proof idea:** Strong induction on $\sum H$. Loser empties a maximum pile $m = \max(H)$; every winning reply removes $d \le m$, so $2(d + W(H'')) \le 2d + (\sum H - m - d) \le \sum H$.

### Theorem 2 — Exact Solution for All Paired $\mathcal{P}$-Positions (Sharpness of Theorem 1)

For every list $L = [a_1, \dots, a_m]$ and paired position $\mathrm{pairedHeaps}(L) = [a_1, a_1, \dots, a_m, a_m]$:

$$
W(\mathrm{pairedHeaps}(L)) = V(\mathrm{pairedHeaps}(L)) = \sum L.
$$

- **Lean 4:** `CashNim.cashW_paired`, `CashNim.cashV_paired` (and 2-pile corollary `CashNim.cashW_two_equal`, `CashNim.cashV_two_equal`).
- **Proof idea:** Upper bound on $W$ follows from Theorem 1; lower bound follows by Winner's copycat strategy mirroring each Loser move in the matching pile of the pair.

### Theorem 3 — Universal Sharp Exponential Bound / Logarithmic Winner Floor

For **every** Cash Nim position $H$ with total coins $n = \sum H$ (arbitrary $k$ piles):

1. If $H$ is a $\mathcal{P}$-position ($\mathrm{nimSum}(H) = 0$):

$$
n + 2 \le 2^{W(H) + 1} \qquad \Longleftrightarrow \qquad W(H) \ge \lceil \log_2(n + 2) \rceil - 1, \quad V(H) \le n + 1 - \lceil \log_2(n + 2) \rceil.
$$

2. If $H$ is an $\mathcal{N}$-position ($\mathrm{nimSum}(H) \ne 0$):

$$
n + 1 \le 2^{W(H)} \qquad \Longleftrightarrow \qquad W(H) \ge \lceil \log_2(n + 1) \rceil, \quad V(H) \le n - \lceil \log_2(n + 1) \rceil.
$$

- **Lean 4:** `CashNim.heapSum_le_pow_cashW_P`, `CashNim.heapSum_le_pow_cashW_N`.
- **Proof idea:** Strong induction on $w = W(H)$. From an optimal Loser move $H \to H'$ and any winning move $H' \to H''$ removing $d \ge 1$ coins, $W(H'') \le w - d$, giving $\sum H' = \sum H'' + d \le 2^{w - d + 1} - 2 + d \le 2^w - 1$. Since $\bigoplus H = 0$, the reduced pile satisfies $a_j = \bigoplus_{i \ne j} a_i \le \sum_{i \ne j} a_i \le \sum H'$, yielding $\sum H \le 2 \sum H' \le 2^{w+1} - 2$.

### Theorem 4 — Exact Solution for the Extremal Power-of-2 Families (Sharpness of Theorem 3)

Define $\mathrm{pow2List}(w) = [2^{w-1}, \dots, 2, 1]$ and $\mathrm{extremalP}(w) = [2^w - 1, 2^{w-1}, \dots, 2, 1]$ (with $\mathrm{extremalP}(0) = []$). Then for every $w \ge 0$:

$$
W(\mathrm{extremalP}(w)) = w, \qquad V(\mathrm{extremalP}(w)) = 2^{w+1} - 2 - w,
$$

and for every $w \ge 1$:

$$
W(\mathrm{pow2List}(w)) = w, \qquad V(\mathrm{pow2List}(w)) = 2^w - 1 - w.
$$

- **Lean 4:** `CashNim.cashW_extremalP`, `CashNim.cashV_extremalP`, `CashNim.cashW_extremalN`, `CashNim.cashV_extremalN`.
- **Proof idea:** Lower bounds follow immediately from Theorem 3; upper bounds follow by induction using the uniqueness of the winning move $2^w \to 2^w - 1$ (taking $1$ coin) in $\mathrm{pow2List}(w+1)$ (`pow2List_unique_winMove`).

### Theorem 5 — Exact Closed-Form for the Infinite 3-Pile Family $[1, 2k, 2k+1]$

For every $k \in \mathbb{N}$:

$$
W([1, 2k, 2k+1]) = k + 1, \qquad V([1, 2k, 2k+1]) = 3k + 1.
$$

- **Lean 4:** `CashNim.cashW_three_one`, `CashNim.cashV_three_one`.

---

## 4. Verification & Axiom Audit

### Lean 4 (`v4.36.0`) Compilation

`CashNim.lean` (1,348 lines, 100% `Init`-only, zero external imports) compiles cleanly with exit code 0 and zero warnings. Every main theorem depends only on standard Lean axioms:

```text
'CashNim.cashW_le_half_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashV_ge_half_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashW_paired' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashV_paired' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.heapSum_le_pow_cashW_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.heapSum_le_pow_cashW_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashW_extremalP' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashV_extremalP' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashW_extremalN' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashV_extremalN' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashW_three_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'CashNim.cashV_three_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification (`verify_all.py`)

- Exhaustively verified Theorems 1 and 3 on all 182 $\mathcal{P}$-positions and 1,415 $\mathcal{N}$-positions across all integer partitions with total coins $n \le 18$.
- Confirmed that the tight $\mathcal{P}$-positions achieving $n = 2^{w+1} - 2$ for $n \le 18$ are uniquely `()`, `(1, 1)`, `(3, 2, 1)`, and `(7, 4, 2, 1)`.
- Verified Theorem 2 on 40 multi-pair instances (2, 4, and 6 piles), Theorem 4 for $w = 0, \dots, 5$, and Theorem 5 for $k = 0, \dots, 30$.
- Verified Albert & Nowakowski's benchmark example `(15, 12, 3)`: $W = 6$, $V = 24$, with optimal first move `15 -> 8` forcing the unique winning reply `12 -> 11`.

---

## 5. Remaining Open Directions

While Theorems 1–5 establish the exact global range of $V(H)$ across all $k$-pile Cash Nim positions ($n/2 \le V(H) \le n + 1 - \lceil \log_2(n+2) \rceil$ for $\mathcal{P}$-positions, both bounds sharp) and exact closed forms for paired positions, extremal power-of-2 positions, and $[1, 2k, 2k+1]$, a general polynomial-time algorithm or closed-form formula computing $V(a_1, \dots, a_k)$ for an arbitrary $k$-pile input remains open.
