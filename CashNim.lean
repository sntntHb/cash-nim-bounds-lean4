/-
  Cash Nim (Problem 10 of FORM-20794: Open Problems at the 2002 Dagstuhl Seminar
  on Algorithmic Combinatorial Game Theory, M. Albert & R. J. Nowakowski, 2002/2004).

  100% standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).

  We formalize Cash Nim from first principles for arbitrary k-pile positions `H : List Nat`
  and prove five general theorems:
    1. Universal Half-Coin Lower Bound for P-positions:
         nimSum H = 0 → 2 * cashW H ≤ heapSum H  (and heapSum H ≤ 2 * cashV H)
    2. Exact Value for All Paired P-positions (sharpness of Theorem 1):
         cashW (pairedHeaps L) = heapSum L  and  cashV (pairedHeaps L) = heapSum L
    3. Universal Sharp Exponential Bound / Logarithmic Winner Floor (all k, all n):
         nimSum H = 0 → heapSum H + 2 ≤ 2 ^ (cashW H + 1)
         nimSum H ≠ 0 → heapSum H + 1 ≤ 2 ^ (cashW H)
    4. Exact Value for the Extremal Power-of-2 Families (sharpness of Theorem 3 for all w):
         cashW (extremalP w) = w,   cashV (extremalP w) = 2 ^ (w + 1) - 2 - w
         cashW (pow2List w)  = w,   cashV (pow2List w)  = 2 ^ w - 1 - w  (w ≥ 1)
    5. Exact Closed-Form for the Infinite 3-Pile Family [1, 2k, 2k+1]:
         cashW [1, 2 * k, 2 * k + 1] = k + 1,   cashV [1, 2 * k, 2 * k + 1] = 3 * k + 1
-/

namespace CashNim

/-! ## Section 1: Bitwise XOR Arithmetic Lemmas -/

private theorem xor_div_two (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two]

private theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h0 : ((a ^^^ b).testBit 0) = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hab | hab <;>
  simp_all

theorem xor_le_add (a b : Nat) : a ^^^ b ≤ a + b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)
      have hrec : (a / 2) ^^^ (b / 2) ≤ a / 2 + b / 2 := ih (a / 2) hlt (b / 2)
      have hdiv := xor_div_two a b
      have hmod := xor_mod_two a b
      have hmod_le : (a ^^^ b) % 2 ≤ a % 2 + b % 2 := by
        rw [hmod]
        exact Nat.mod_le _ _
      omega

private theorem testBit_eq_true_of_ge_lt {n k : Nat} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) :
    n.testBit k = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hdiv : n / 2 ^ k = 1 := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hge : 1 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h1)
    have hlt : n / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by
      have : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      omega)
    omega
  simp [hdiv]

private theorem testBit_gt_log2_eq_false {x i : Nat} (hx : x ≠ 0) (hi : x.log2 < i) :
    x.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have h1 : x < 2 ^ (x.log2 + 1) := (Nat.log2_lt hx).mp (Nat.lt_succ_self _)
  have h2 : 2 ^ (x.log2 + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  omega

private theorem lt_of_testBit_diff {u v k : Nat}
    (hhi : ∀ i, k < i → u.testBit i = v.testBit i)
    (hu : u.testBit k = false) (hv : v.testBit k = true) : u < v := by
  induction k generalizing u v with
  | zero =>
    have hdiv : u / 2 = v / 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact hhi (i + 1) (Nat.succ_pos i)
    rw [Nat.testBit_zero] at hu hv
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1 <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1 <;>
    simp_all <;> omega
  | succ k ih =>
    have hlt_div : u / 2 < v / 2 := by
      apply ih
      · intro i hi
        rw [Nat.testBit_div_two, Nat.testBit_div_two]
        exact hhi (i + 1) (Nat.succ_lt_succ hi)
      · rw [Nat.testBit_div_two]; exact hu
      · rw [Nat.testBit_div_two]; exact hv
    omega

theorem xor_lt_of_hi_bit {a x : Nat} (hx : x ≠ 0) (hbit : a.testBit x.log2 = true) :
    a ^^^ x < a := by
  apply lt_of_testBit_diff (k := x.log2)
  · intro i hi
    rw [Nat.testBit_xor, testBit_gt_log2_eq_false hx hi]
    simp
  · rw [Nat.testBit_xor, hbit, Nat.testBit_log2 hx]
    rfl
  · exact hbit

theorem xor_right_cancel {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have := congrArg (· ^^^ c) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this

theorem xor_left_cancel {a b c : Nat} (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [Nat.xor_comm c a, Nat.xor_comm c b] at h
  exact xor_right_cancel h

/-! ## Section 2: Nim Positions, Heap Sum, Nim-Sum, and Moves -/

def heapSum : List Nat → Nat
  | [] => 0
  | a :: t => a + heapSum t

def nimSum : List Nat → Nat
  | [] => 0
  | a :: t => a ^^^ nimSum t

theorem heapSum_append (l₁ l₂ : List Nat) : heapSum (l₁ ++ l₂) = heapSum l₁ + heapSum l₂ := by
  induction l₁ with
  | nil => simp [heapSum]
  | cons a t ih => simp [heapSum, ih, Nat.add_assoc]

theorem nimSum_append (l₁ l₂ : List Nat) : nimSum (l₁ ++ l₂) = nimSum l₁ ^^^ nimSum l₂ := by
  induction l₁ with
  | nil => simp [nimSum]
  | cons a t ih => simp [nimSum, ih, Nat.xor_assoc]

theorem nimSum_le_heapSum (H : List Nat) : nimSum H ≤ heapSum H := by
  induction H with
  | nil => simp [nimSum, heapSum]
  | cons a t ih =>
    simp only [nimSum, heapSum]
    have h1 := xor_le_add a (nimSum t)
    omega

/-- A legal Nim move removes `r ≥ 1` coins from a single pile, reducing `a` to `a' < a`. -/
def Move (H H' : List Nat) (r : Nat) : Prop :=
  ∃ pre a post a', H = pre ++ a :: post ∧ H' = pre ++ a' :: post ∧ a' < a ∧ r = a - a'

/-- A winning Nim move is a legal move landing in a P-position (`nimSum H' = 0`). -/
def WinMove (H H' : List Nat) (r : Nat) : Prop :=
  Move H H' r ∧ nimSum H' = 0

theorem move_sum_eq {H H' : List Nat} {r : Nat} (hm : Move H H' r) :
    heapSum H' + r = heapSum H := by
  rcases hm with ⟨pre, a, post, a', rfl, rfl, hlt, rfl⟩
  simp only [heapSum_append, heapSum]
  omega

theorem move_r_pos {H H' : List Nat} {r : Nat} (hm : Move H H' r) : 0 < r := by
  rcases hm with ⟨_, a, _, a', _, _, hlt, rfl⟩
  omega

theorem move_sum_lt {H H' : List Nat} {r : Nat} (hm : Move H H' r) :
    heapSum H' < heapSum H := by
  have h1 := move_sum_eq hm
  have h2 := move_r_pos hm
  omega

theorem nimSum_move_ne_zero {H H' : List Nat} {r : Nat}
    (hP : nimSum H = 0) (hm : Move H H' r) : nimSum H' ≠ 0 := by
  rcases hm with ⟨pre, a, post, a', rfl, rfl, hlt, _⟩
  intro h0
  rw [nimSum_append, nimSum] at hP h0
  have heq : a ^^^ nimSum post = a' ^^^ nimSum post := by
    apply xor_left_cancel (c := nimSum pre)
    rw [hP, h0]
  have ha : a = a' := xor_right_cancel heq
  omega

private theorem exists_elem_testBit_true {H : List Nat} {k : Nat}
    (h : (nimSum H).testBit k = true) :
    ∃ pre a post, H = pre ++ a :: post ∧ a.testBit k = true := by
  induction H with
  | nil => simp [nimSum] at h
  | cons a t ih =>
    simp only [nimSum, Nat.testBit_xor] at h
    cases ha : a.testBit k
    · rw [ha] at h
      simp at h
      rcases ih h with ⟨pre, b, post, rfl, hb⟩
      exact ⟨a :: pre, b, post, rfl, hb⟩
    · exact ⟨[], a, t, rfl, ha⟩

/-- Bouton's Theorem: every N-position has at least one winning move to a P-position. -/
theorem exists_winMove_of_nimSum_ne_zero {H : List Nat} (hN : nimSum H ≠ 0) :
    ∃ H' r, WinMove H H' r := by
  have hbit : (nimSum H).testBit (nimSum H).log2 = true := Nat.testBit_log2 hN
  rcases exists_elem_testBit_true hbit with ⟨pre, a, post, hEq, ha⟩
  let x := nimSum H
  let a' := a ^^^ x
  have hlt : a' < a := xor_lt_of_hi_bit hN ha
  refine ⟨pre ++ a' :: post, a - a', ⟨pre, a, post, a', hEq, rfl, hlt, rfl⟩, ?_⟩
  have hH : nimSum pre ^^^ (a ^^^ nimSum post) = x := by
    have := congrArg nimSum hEq
    simpa [nimSum_append, nimSum] using this.symm
  rw [nimSum_append, nimSum]
  change nimSum pre ^^^ ((a ^^^ x) ^^^ nimSum post) = 0
  have h1 : nimSum pre ^^^ ((a ^^^ x) ^^^ nimSum post) =
      (nimSum pre ^^^ (a ^^^ nimSum post)) ^^^ x := by
    rw [Nat.xor_comm a x, Nat.xor_assoc x a (nimSum post),
        ← Nat.xor_assoc (nimSum pre) x, Nat.xor_comm (nimSum pre) x,
        Nat.xor_assoc x (nimSum pre), Nat.xor_comm x]
  rw [h1, hH, Nat.xor_self]

theorem exists_move_of_heapSum_pos {H : List Nat} (hpos : 0 < heapSum H) :
    ∃ H' r, Move H H' r := by
  induction H with
  | nil => simp [heapSum] at hpos
  | cons a t ih =>
    by_cases ha : 0 < a
    · exact ⟨0 :: t, a, [], a, t, 0, rfl, rfl, ha, by omega⟩
    · have ha0 : a = 0 := by omega
      have ht : 0 < heapSum t := by simp [heapSum, ha0] at hpos; exact hpos
      rcases ih ht with ⟨t', r, pre, b, post, b', rfl, rfl, hlt, rfl⟩
      exact ⟨a :: (pre ++ b' :: post), b - b', a :: pre, b, post, b', rfl, rfl, hlt, rfl⟩

/-! ## Section 3: Computable Move Generation and Exact Cash Nim Minimax Value -/

/-- All reductions `(a', a - a')` for `0 ≤ a' < a`. -/
def reducePile : Nat → List (Nat × Nat)
  | 0 => []
  | a + 1 => (a, 1) :: (reducePile a).map (fun p => (p.1, p.2 + 1))

private theorem mem_reducePile_iff (a a' r : Nat) :
    (a', r) ∈ reducePile a ↔ a' < a ∧ r = a - a' := by
  induction a generalizing a' r with
  | zero => simp [reducePile]
  | succ a ih =>
    simp only [reducePile, List.mem_cons, List.mem_map, Prod.mk.injEq]
    constructor
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨⟨x, y⟩, hmem, rfl, rfl⟩
      · exact ⟨Nat.lt_succ_self _, by omega⟩
      · have ⟨hlt, hr⟩ := (ih x y).mp hmem
        exact ⟨Nat.lt_succ_of_lt hlt, by omega⟩
    · intro ⟨hlt, hr⟩
      by_cases heq : a' = a
      · subst heq; left; exact ⟨rfl, by omega⟩
      · right
        have hlt' : a' < a := by omega
        refine ⟨(a', a - a'), (ih a' (a - a')).mpr ⟨hlt', rfl⟩, rfl, by omega⟩

/-- All legal Nim moves `(H', r)` from position `H`. -/
def allMoves : List Nat → List (List Nat × Nat)
  | [] => []
  | a :: t =>
    (reducePile a).map (fun p => (p.1 :: t, p.2)) ++
    (allMoves t).map (fun p => (a :: p.1, p.2))

theorem mem_allMoves_iff (H H' : List Nat) (r : Nat) :
    (H', r) ∈ allMoves H ↔ Move H H' r := by
  induction H generalizing H' r with
  | nil =>
    constructor
    · simp [allMoves]
    · rintro ⟨pre, a, post, _, h, _, _, _⟩
      cases pre <;> simp at h
  | cons a t ih =>
    simp only [allMoves, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with ⟨⟨a', r'⟩, hmem, hEq⟩ | ⟨⟨t', r'⟩, hmem, hEq⟩
      · injection hEq with hH' hr; subst hH' hr
        have ⟨hlt, hr⟩ := (mem_reducePile_iff a a' r').mp hmem
        exact ⟨[], a, t, a', rfl, rfl, hlt, hr⟩
      · injection hEq with hH' hr; subst hH' hr
        rcases (ih t' r').mp hmem with ⟨pre, b, post, b', rfl, rfl, hlt, hr⟩
        exact ⟨a :: pre, b, post, b', rfl, rfl, hlt, hr⟩
    · rintro ⟨pre, b, post, b', hH, hH', hlt, hr⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hH
        rcases hH with ⟨rfl, rfl⟩
        left
        refine ⟨(b', r), (mem_reducePile_iff a b' r).mpr ⟨hlt, hr⟩, ?_⟩
        simp [hH']
      | cons x pre' =>
        simp only [List.cons_append, List.cons.injEq] at hH
        rcases hH with ⟨rfl, rfl⟩
        right
        refine ⟨(pre' ++ b' :: post, r), (ih _ _).mpr ⟨pre', b, post, b', rfl, rfl, hlt, hr⟩, ?_⟩
        simp [hH']

/-- Minimum of a function `f` over a list of moves, initialized with `acc`. -/
def minMoves (f : List Nat → Nat) (acc : Nat) : List (List Nat × Nat) → Nat
  | [] => acc
  | p :: ps => minMoves f (Nat.min acc (f p.1)) ps

/-- Maximum of `r + f H'` over winning moves `(H', r)` (`nimSum H' = 0`). -/
def maxWinMoves (f : List Nat → Nat) (acc : Nat) : List (List Nat × Nat) → Nat
  | [] => acc
  | p :: ps =>
    let acc' := if nimSum p.1 = 0 then Nat.max acc (p.2 + f p.1) else acc
    maxWinMoves f acc' ps

private theorem minMoves_le_acc (f : List Nat → Nat) (acc : Nat) (l : List (List Nat × Nat)) :
    minMoves f acc l ≤ acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [minMoves]
    exact Nat.le_trans (ih _) (Nat.min_le_left _ _)

private theorem minMoves_le_mem (f : List Nat → Nat) (acc : Nat) (l : List (List Nat × Nat))
    {p : List Nat × Nat} (hp : p ∈ l) : minMoves f acc l ≤ f p.1 := by
  induction l generalizing acc with
  | nil => cases hp
  | cons q qs ih =>
    simp only [minMoves]
    cases hp with
    | head => exact Nat.le_trans (minMoves_le_acc f _ qs) (Nat.min_le_right _ _)
    | tail _ hmem => exact ih _ hmem

private theorem minMoves_eq_acc_or_mem (f : List Nat → Nat) (acc : Nat)
    (l : List (List Nat × Nat)) :
    minMoves f acc l = acc ∨ ∃ p ∈ l, minMoves f acc l = f p.1 := by
  induction l generalizing acc with
  | nil => left; rfl
  | cons q qs ih =>
    simp only [minMoves]
    rcases ih (Nat.min acc (f q.1)) with hEq | ⟨p, hp, hEq⟩
    · rw [hEq]
      by_cases h : acc ≤ f q.1
      · left; exact Nat.min_eq_left h
      · right; exact ⟨q, List.mem_cons_self, Nat.min_eq_right (Nat.le_of_not_le h)⟩
    · right; exact ⟨p, List.mem_cons_of_mem _ hp, hEq⟩

private theorem le_maxWinMoves_acc (f : List Nat → Nat) (acc : Nat) (l : List (List Nat × Nat)) :
    acc ≤ maxWinMoves f acc l := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [maxWinMoves]
    split
    · exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
    · exact ih _

private theorem le_maxWinMoves_mem (f : List Nat → Nat) (acc : Nat) (l : List (List Nat × Nat))
    {p : List Nat × Nat} (hp : p ∈ l) (hP : nimSum p.1 = 0) :
    p.2 + f p.1 ≤ maxWinMoves f acc l := by
  induction l generalizing acc with
  | nil => cases hp
  | cons q qs ih =>
    simp only [maxWinMoves]
    cases hp with
    | head =>
      simp only [hP, ite_true]
      exact Nat.le_trans (Nat.le_max_right _ _) (le_maxWinMoves_acc f _ qs)
    | tail _ hmem =>
      exact ih _ hmem

private theorem maxWinMoves_eq_acc_or_mem (f : List Nat → Nat) (acc : Nat)
    (l : List (List Nat × Nat)) :
    maxWinMoves f acc l = acc ∨ ∃ p ∈ l, nimSum p.1 = 0 ∧ maxWinMoves f acc l = p.2 + f p.1 := by
  induction l generalizing acc with
  | nil => left; rfl
  | cons q qs ih =>
    simp only [maxWinMoves]
    split
    · rename_i hq
      rcases ih (Nat.max acc (q.2 + f q.1)) with hEq | ⟨p, hp, hP, hEq⟩
      · rw [hEq]
        by_cases h : acc ≤ q.2 + f q.1
        · right; exact ⟨q, List.mem_cons_self, hq, Nat.max_eq_right h⟩
        · left; exact Nat.max_eq_left (Nat.le_of_not_le h)
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hP, hEq⟩
    · rcases ih acc with hEq | ⟨p, hp, hP, hEq⟩
      · left; exact hEq
      · right; exact ⟨p, List.mem_cons_of_mem _ hp, hP, hEq⟩

/--
  Exact Cash Nim minimax value `cashW H`: the number of coins collected by the
  Winner under optimal play from position `H` (with Loser maximizing own coins
  and Winner minimizing Loser's coins subject to always making a winning Nim move).
-/
def cashW (H : List Nat) : Nat :=
  if _ : heapSum H = 0 then 0
  else if _ : nimSum H = 0 then
    (allMoves H).attach.foldl
      (fun acc ⟨p, hp⟩ =>
        have : heapSum p.1 < heapSum H := move_sum_lt ((mem_allMoves_iff H p.1 p.2).mp hp)
        Nat.min acc (cashW p.1))
      (heapSum H)
  else
    (allMoves H).attach.foldl
      (fun acc ⟨p, hp⟩ =>
        have : heapSum p.1 < heapSum H := move_sum_lt ((mem_allMoves_iff H p.1 p.2).mp hp)
        if nimSum p.1 = 0 then Nat.max acc (p.2 + cashW p.1) else acc)
      0
termination_by heapSum H

/-- The maximum payoff the Loser can guarantee in Cash Nim from position `H`. -/
def cashV (H : List Nat) : Nat := heapSum H - cashW H

private theorem foldl_attach_min_eq (f : List Nat → Nat) (l : List (List Nat × Nat))
    (g : (p : {x // x ∈ l}) → Nat) (hg : ∀ p, g p = f p.1.1) (acc : Nat) :
    l.attach.foldl (fun a p => Nat.min a (g p)) acc = minMoves f acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.attach_cons, List.foldl_cons, minMoves, hg ⟨q, List.mem_cons_self⟩]
    rw [List.foldl_map]
    exact ih (fun p => g ⟨p.1, List.mem_cons_of_mem _ p.2⟩)
             (fun p => hg ⟨p.1, List.mem_cons_of_mem _ p.2⟩) _

private theorem foldl_attach_max_eq (f : List Nat → Nat) (l : List (List Nat × Nat))
    (g : (p : {x // x ∈ l}) → Nat) (hg : ∀ p, g p = f p.1.1) (acc : Nat) :
    l.attach.foldl (fun a p => if nimSum p.1.1 = 0 then Nat.max a (p.1.2 + g p) else a) acc =
      maxWinMoves f acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.attach_cons, List.foldl_cons, maxWinMoves, hg ⟨q, List.mem_cons_self⟩]
    rw [List.foldl_map]
    exact ih (fun p => g ⟨p.1, List.mem_cons_of_mem _ p.2⟩)
             (fun p => hg ⟨p.1, List.mem_cons_of_mem _ p.2⟩) _

theorem cashW_eq_zero_of_sum_zero {H : List Nat} (h0 : heapSum H = 0) : cashW H = 0 := by
  rw [cashW]
  simp [h0]

theorem cashW_eq_minMoves {H : List Nat} (h0 : heapSum H ≠ 0) (hP : nimSum H = 0) :
    cashW H = minMoves cashW (heapSum H) (allMoves H) := by
  conv => lhs; rw [cashW]
  simp only [h0, hP, dite_false, dite_true]
  exact foldl_attach_min_eq cashW (allMoves H) _ (fun _ => rfl) (heapSum H)

theorem cashW_eq_maxWinMoves {H : List Nat} (hN : nimSum H ≠ 0) :
    cashW H = maxWinMoves cashW 0 (allMoves H) := by
  have h0 : heapSum H ≠ 0 := by
    intro hs
    have hle := nimSum_le_heapSum H
    omega
  conv => lhs; rw [cashW]
  simp only [h0, hN, dite_false]
  exact foldl_attach_max_eq cashW (allMoves H) _ (fun _ => rfl) 0

/-- Fundamental bound: Winner never collects more than the total coins on the board. -/
theorem cashW_le_heapSum (H : List Nat) : cashW H ≤ heapSum H := by
  induction hS : heapSum H using Nat.strongRecOn generalizing H with
  | ind S ih =>
    by_cases h0 : heapSum H = 0
    · rw [cashW_eq_zero_of_sum_zero h0]; omega
    · by_cases hP : nimSum H = 0
      · rw [cashW_eq_minMoves h0 hP, ← hS]
        exact minMoves_le_acc cashW (heapSum H) (allMoves H)
      · rw [cashW_eq_maxWinMoves hP]
        rcases maxWinMoves_eq_acc_or_mem cashW 0 (allMoves H) with hEq | ⟨⟨H', r⟩, hmem, _, hEq⟩
        · rw [hEq]; exact Nat.zero_le _
        · rw [hEq]
          dsimp only
          have hm := (mem_allMoves_iff H H' r).mp hmem
          have hlt := move_sum_lt hm
          have hsum := move_sum_eq hm
          have hrec := ih (heapSum H') (by omega) H' rfl
          omega

/-- Conservation of coins: Loser's payoff + Winner's coins = total coins. -/
theorem cashV_add_cashW (H : List Nat) : cashV H + cashW H = heapSum H := by
  unfold cashV
  have hle := cashW_le_heapSum H
  omega

/-- Minimax Specification 1: At a P-position, Loser can guarantee `cashW H ≤ cashW H'` for any move. -/
theorem cashW_le_of_move {H H' : List Nat} {r : Nat}
    (hP : nimSum H = 0) (hm : Move H H' r) : cashW H ≤ cashW H' := by
  have h0 : heapSum H ≠ 0 := by
    have := move_sum_lt hm; omega
  rw [cashW_eq_minMoves h0 hP]
  exact minMoves_le_mem cashW (heapSum H) (allMoves H) ((mem_allMoves_iff H H' r).mpr hm)

/-- Minimax Specification 2: At a non-empty P-position, Loser has an optimal move achieving `cashW H`. -/
theorem exists_opt_loser_move {H : List Nat} (hpos : 0 < heapSum H) (hP : nimSum H = 0) :
    ∃ H' r, Move H H' r ∧ cashW H = cashW H' := by
  have h0 : heapSum H ≠ 0 := by omega
  rw [cashW_eq_minMoves h0 hP]
  rcases minMoves_eq_acc_or_mem cashW (heapSum H) (allMoves H) with hEq | ⟨⟨H', r⟩, hmem, hEq⟩
  · -- Even if minMoves equals heapSum H, every move has cashW H' ≤ heapSum H' < heapSum H, contradiction!
    rcases exists_move_of_heapSum_pos hpos with ⟨H', r, hm⟩
    have hle := minMoves_le_mem cashW (heapSum H) (allMoves H) ((mem_allMoves_iff H H' r).mpr hm)
    dsimp only at hle
    have hlt := move_sum_lt hm
    have hbd := cashW_le_heapSum H'
    omega
  · exact ⟨H', r, (mem_allMoves_iff H H' r).mp hmem, hEq⟩

/-- Minimax Specification 3: At an N-position, Winner guarantees `r + cashW H' ≤ cashW H` for any winning move. -/
theorem le_cashW_of_winMove {H H' : List Nat} {r : Nat}
    (hN : nimSum H ≠ 0) (hw : WinMove H H' r) : r + cashW H' ≤ cashW H := by
  rw [cashW_eq_maxWinMoves hN]
  exact le_maxWinMoves_mem cashW 0 (allMoves H) ((mem_allMoves_iff H H' r).mpr hw.1) hw.2

/-- Minimax Specification 4: At an N-position, Winner has an optimal winning move achieving `cashW H`. -/
theorem exists_opt_winner_move {H : List Nat} (hN : nimSum H ≠ 0) :
    ∃ H' r, WinMove H H' r ∧ cashW H = r + cashW H' := by
  rw [cashW_eq_maxWinMoves hN]
  rcases maxWinMoves_eq_acc_or_mem cashW 0 (allMoves H) with hEq | ⟨⟨H', r⟩, hmem, hP', hEq⟩
  · -- Contradiction: Bouton's theorem gives a winning move with r ≥ 1, so maxWinMoves ≥ 1 > 0
    rcases exists_winMove_of_nimSum_ne_zero hN with ⟨H', r, hw⟩
    have hle := le_maxWinMoves_mem cashW 0 (allMoves H) ((mem_allMoves_iff H H' r).mpr hw.1) hw.2
    have hpos := move_r_pos hw.1
    omega
  · exact ⟨H', r, ⟨(mem_allMoves_iff H H' r).mp hmem, hP'⟩, hEq⟩

/-! ## Section 4: Theorem 1 — Universal Half-Coin Bound for All P-positions -/

private theorem exists_max_elem {H : List Nat} (hpos : 0 < heapSum H) :
    ∃ pre m post, H = pre ++ m :: post ∧ 0 < m ∧
      (∀ x ∈ pre, x ≤ m) ∧ (∀ x ∈ post, x ≤ m) := by
  induction H with
  | nil => simp [heapSum] at hpos
  | cons a t ih =>
    by_cases ht : heapSum t = 0
    · have ha : 0 < a := by simp [heapSum, ht] at hpos; exact hpos
      have hall0 : ∀ x ∈ t, x ≤ a := by
        intro x hx
        have : x ≤ heapSum t := by
          clear ha hpos ih ht
          induction t with
          | nil => cases hx
          | cons y ys ihy =>
            cases hx with
            | head => simp [heapSum]
            | tail _ hmem => have := ihy hmem; simp [heapSum]; omega
        omega
      exact ⟨[], a, t, rfl, ha, by simp, hall0⟩
    · rcases ih (Nat.pos_of_ne_zero ht) with ⟨pre, m, post, rfl, hm, hpre, hpost⟩
      by_cases ham : a ≤ m
      · refine ⟨a :: pre, m, post, rfl, hm, ?_, hpost⟩
        intro x hx
        cases hx with
        | head => exact ham
        | tail _ hmem => exact hpre x hmem
      · refine ⟨[], a, pre ++ m :: post, rfl, by omega, by simp, ?_⟩
        intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx1 | rfl | hx2
        · have := hpre x hx1; omega
        · omega
        · have := hpost x hx2; omega

private theorem move_elem_le {H H' : List Nat} {r M : Nat}
    (hm : Move H H' r) (hall : ∀ x ∈ H, x ≤ M) : r ≤ M := by
  rcases hm with ⟨pre, a, post, a', rfl, rfl, hlt, rfl⟩
  have ha : a ≤ M := hall a (by simp)
  omega

/--
  Theorem 1 (Universal Half-Coin Lower Bound for P-positions):
  In ANY k-pile P-position H (nimSum H = 0), the Loser can always guarantee
  at least half of all coins: 2 * cashW H ≤ heapSum H (equivalently heapSum H ≤ 2 * cashV H).
-/
theorem cashW_le_half_sum (H : List Nat) (hP : nimSum H = 0) :
    2 * cashW H ≤ heapSum H := by
  induction hS : heapSum H using Nat.strongRecOn generalizing H with
  | ind S ih =>
    by_cases h0 : heapSum H = 0
    · rw [cashW_eq_zero_of_sum_zero h0]; omega
    · rcases exists_max_elem (Nat.pos_of_ne_zero h0) with ⟨pre, m, post, hEq, hm_pos, hpre, hpost⟩
      -- Loser empties the largest pile m → 0
      let H' := pre ++ 0 :: post
      have hmove : Move H H' m := ⟨pre, m, post, 0, hEq, rfl, hm_pos, by omega⟩
      have hN' : nimSum H' ≠ 0 := nimSum_move_ne_zero hP hmove
      have hle_W : cashW H ≤ cashW H' := cashW_le_of_move hP hmove
      -- Consider Winner's optimal winning move from H'
      rcases exists_opt_winner_move hN' with ⟨H'', d, hwin, hW'_eq⟩
      have hall' : ∀ x ∈ H', x ≤ m := by
        intro x hx
        simp only [H', List.mem_append, List.mem_cons] at hx
        rcases hx with hx1 | rfl | hx2
        · exact hpre x hx1
        · exact Nat.zero_le m
        · exact hpost x hx2
      have hd_le : d ≤ m := move_elem_le hwin.1 hall'
      have hsum1 : heapSum H' + m = heapSum H := move_sum_eq hmove
      have hsum2 : heapSum H'' + d = heapSum H' := move_sum_eq hwin.1
      have hlt'' : heapSum H'' < S := by omega
      have hrec : 2 * cashW H'' ≤ heapSum H'' := ih (heapSum H'') hlt'' H'' hwin.2 rfl
      omega

theorem cashV_ge_half_sum (H : List Nat) (hP : nimSum H = 0) :
    heapSum H ≤ 2 * cashV H := by
  have h1 := cashW_le_half_sum H hP
  have h2 := cashV_add_cashW H
  omega

/-! ## Section 5: Theorem 2 — Exact Solution for All Paired P-positions -/

/-- Converts `[a₁, ..., aₘ]` into the paired position `[a₁, a₁, ..., aₘ, aₘ]`. -/
def pairedHeaps : List Nat → List Nat
  | [] => []
  | a :: t => a :: a :: pairedHeaps t

theorem heapSum_paired (L : List Nat) : heapSum (pairedHeaps L) = 2 * heapSum L := by
  induction L with
  | nil => simp [pairedHeaps, heapSum]
  | cons a t ih => simp [pairedHeaps, heapSum, ih]; omega

theorem nimSum_paired (L : List Nat) : nimSum (pairedHeaps L) = 0 := by
  induction L with
  | nil => simp [pairedHeaps, nimSum]
  | cons a t ih =>
    simp only [pairedHeaps, nimSum, ih, Nat.xor_zero, Nat.xor_self]

/-- Helper: any move on `pairedHeaps L` can be mirrored by Winner to a smaller `pairedHeaps L'`. -/
private theorem paired_copycat_response (L : List Nat) {H' : List Nat} {r : Nat}
    (hm : Move (pairedHeaps L) H' r) :
    ∃ L', WinMove H' (pairedHeaps L') r ∧ heapSum L' + r = heapSum L := by
  induction L generalizing H' r with
  | nil =>
    rcases hm with ⟨pre, a, post, _, h, _, _, _⟩
    cases pre <;> simp [pairedHeaps] at h
  | cons a t ih =>
    rcases hm with ⟨pre, b, post, b', hH, hH', hlt, hr⟩
    cases pre with
    | nil =>
      -- Move was on the first copy of `a`
      simp only [pairedHeaps, List.nil_append, List.cons.injEq] at hH
      rcases hH with ⟨rfl, rfl⟩
      refine ⟨b' :: t, ⟨⟨[b'], a, pairedHeaps t, b', by simp [hH'], by simp [pairedHeaps], hlt, hr⟩,
        nimSum_paired (b' :: t)⟩, ?_⟩
      simp [heapSum]; omega
    | cons x pre1 =>
      cases pre1 with
      | nil =>
        -- Move was on the second copy of `a`
        simp only [pairedHeaps, List.cons_append, List.nil_append, List.cons.injEq] at hH
        rcases hH with ⟨rfl, rfl, rfl⟩
        refine ⟨b' :: t, ⟨⟨[], a, b' :: pairedHeaps t, b', by simp [hH'], by simp [pairedHeaps], hlt, hr⟩,
          nimSum_paired (b' :: t)⟩, ?_⟩
        simp [heapSum]; omega
      | cons y pre2 =>
        -- Move was inside `pairedHeaps t`
        simp only [pairedHeaps, List.cons_append, List.cons.injEq] at hH
        rcases hH with ⟨rfl, rfl, ht⟩
        have hm_t : Move (pairedHeaps t) (pre2 ++ b' :: post) r :=
          ⟨pre2, b, post, b', ht, rfl, hlt, hr⟩
        rcases ih hm_t with ⟨t', ⟨⟨p2, c, q2, c', h1, h2, hlt2, hr2⟩, _⟩, hsum⟩
        refine ⟨a :: t', ⟨⟨a :: a :: p2, c, q2, c', ?_, ?_, hlt2, hr2⟩, nimSum_paired (a :: t')⟩, ?_⟩
        · rw [hH']; simp only [List.cons_append, h1]
        · simp only [pairedHeaps, List.cons_append, h2]
        · simp [heapSum]; omega

/--
  Theorem 2 (Exact Solution for All Paired P-positions — Sharpness of Theorem 1):
  For every list of heap sizes L = [a₁, ..., aₘ],
    cashW (pairedHeaps L) = heapSum L   and   cashV (pairedHeaps L) = heapSum L.
-/
theorem cashW_paired (L : List Nat) : cashW (pairedHeaps L) = heapSum L := by
  have hge : heapSum L ≤ cashW (pairedHeaps L) := by
    induction hS : heapSum L using Nat.strongRecOn generalizing L with
    | ind S ih =>
      by_cases h0 : heapSum L = 0
      · omega
      · have hpos : 0 < heapSum (pairedHeaps L) := by rw [heapSum_paired]; omega
        rcases exists_opt_loser_move hpos (nimSum_paired L) with ⟨H', r, hmove, hW_eq⟩
        have hN' : nimSum H' ≠ 0 := nimSum_move_ne_zero (nimSum_paired L) hmove
        rcases paired_copycat_response L hmove with ⟨L', hwin, hsum'⟩
        have hle_win : r + cashW (pairedHeaps L') ≤ cashW H' := le_cashW_of_winMove hN' hwin
        have hr_pos : 0 < r := move_r_pos hmove
        have hrec : heapSum L' ≤ cashW (pairedHeaps L') := ih (heapSum L') (by omega) L' rfl
        omega
  have hle : cashW (pairedHeaps L) ≤ heapSum L := by
    have h1 := cashW_le_half_sum (pairedHeaps L) (nimSum_paired L)
    rw [heapSum_paired] at h1
    omega
  omega

theorem cashV_paired (L : List Nat) : cashV (pairedHeaps L) = heapSum L := by
  have h1 := cashV_add_cashW (pairedHeaps L)
  rw [heapSum_paired, cashW_paired] at h1
  omega

theorem cashW_two_equal (a : Nat) : cashW [a, a] = a := by
  simpa [pairedHeaps, heapSum] using cashW_paired [a]

theorem cashV_two_equal (a : Nat) : cashV [a, a] = a := by
  simpa [pairedHeaps, heapSum] using cashV_paired [a]

/-! ## Section 6: Theorem 3 — Universal Sharp Exponential Bound / Logarithmic Winner Floor -/

private theorem two_pow_bound_step (w d : Nat) (hd1 : 1 ≤ d) (hdw : d ≤ w) :
    2 ^ (w - d + 1) + d ≤ 2 ^ w + 1 := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have h1 : w - 1 + 1 = w := by omega
      rw [h1]; omega
    · have hrec := ih (by omega) (by omega)
      have hpos : 1 ≤ 2 ^ (w - (k + 1) + 1) := Nat.two_pow_pos _
      have hpow : 2 ^ (w - k + 1) = 2 * 2 ^ (w - (k + 1) + 1) := by
        have heq : w - k + 1 = (w - (k + 1) + 1) + 1 := by omega
        rw [heq, Nat.pow_succ]
        omega
      omega

private theorem heapSum_le_two_mul_after_move {H H' : List Nat} {r : Nat}
    (hP : nimSum H = 0) (hm : Move H H' r) :
    heapSum H ≤ 2 * heapSum H' := by
  rcases hm with ⟨pre, a, post, a', rfl, rfl, _, _⟩
  rw [nimSum_append, nimSum] at hP
  have ha_eq : a = nimSum pre ^^^ nimSum post := by
    apply xor_right_cancel (c := nimSum pre ^^^ nimSum post)
    rw [Nat.xor_self]
    have hcomm : a ^^^ (nimSum pre ^^^ nimSum post) = nimSum pre ^^^ (a ^^^ nimSum post) := by
      rw [← Nat.xor_assoc, Nat.xor_comm a (nimSum pre), Nat.xor_assoc]
    rw [hcomm, hP]
  have ha_le : a ≤ heapSum pre + heapSum post := by
    rw [ha_eq]
    have h1 := xor_le_add (nimSum pre) (nimSum post)
    have h2 := nimSum_le_heapSum pre
    have h3 := nimSum_le_heapSum post
    omega
  simp only [heapSum_append, heapSum]
  omega

/--
  Theorem 3a (Universal Exponential Bound for All P-positions — arbitrary k piles):
  For EVERY P-position H (nimSum H = 0):
      heapSum H + 2 ≤ 2 ^ (cashW H + 1)
  Equivalently, cashW H ≥ ⌈log₂(n + 2)⌉ - 1, and cashV H ≤ n + 1 - ⌈log₂(n + 2)⌉.
-/
theorem heapSum_le_pow_cashW_P (H : List Nat) (hP : nimSum H = 0) :
    heapSum H + 2 ≤ 2 ^ (cashW H + 1) := by
  induction hw : cashW H using Nat.strongRecOn generalizing H with
  | ind w ih =>
    by_cases h0 : heapSum H = 0
    · rw [h0]; have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega
    · rcases exists_opt_loser_move (Nat.pos_of_ne_zero h0) hP with ⟨H', r, hm, hW_eq⟩
      have hN' : nimSum H' ≠ 0 := nimSum_move_ne_zero hP hm
      rcases exists_winMove_of_nimSum_ne_zero hN' with ⟨H'', d, hwin⟩
      have hle_win : d + cashW H'' ≤ cashW H' := le_cashW_of_winMove hN' hwin
      have hd_pos : 1 ≤ d := move_r_pos hwin.1
      have hlt_w : cashW H'' < w := by omega
      have hrec : heapSum H'' + 2 ≤ 2 ^ (cashW H'' + 1) :=
        ih (cashW H'') hlt_w H'' hwin.2 rfl
      have hsum'' : heapSum H'' + d = heapSum H' := move_sum_eq hwin.1
      have hpow_mono : 2 ^ (cashW H'' + 1) ≤ 2 ^ (w - d + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hstep : 2 ^ (w - d + 1) + d ≤ 2 ^ w + 1 :=
        two_pow_bound_step w d hd_pos (by omega)
      have hH'_bd : heapSum H' + 1 ≤ 2 ^ w := by omega
      have hH_le : heapSum H ≤ 2 * heapSum H' := heapSum_le_two_mul_after_move hP hm
      rw [Nat.pow_succ]
      omega

/--
  Theorem 3b (Universal Exponential Bound for All N-positions — arbitrary k piles):
  For EVERY N-position H (nimSum H ≠ 0):
      heapSum H + 1 ≤ 2 ^ (cashW H)
  Equivalently, cashW H ≥ ⌈log₂(n + 1)⌉, and cashV H ≤ n - ⌈log₂(n + 1)⌉.
-/
theorem heapSum_le_pow_cashW_N (H : List Nat) (hN : nimSum H ≠ 0) :
    heapSum H + 1 ≤ 2 ^ (cashW H) := by
  rcases exists_winMove_of_nimSum_ne_zero hN with ⟨H'', d, hwin⟩
  have hle_win : d + cashW H'' ≤ cashW H := le_cashW_of_winMove hN hwin
  have hd_pos : 1 ≤ d := move_r_pos hwin.1
  have hP_bd : heapSum H'' + 2 ≤ 2 ^ (cashW H'' + 1) := heapSum_le_pow_cashW_P H'' hwin.2
  have hsum'' : heapSum H'' + d = heapSum H := move_sum_eq hwin.1
  have hpow_mono : 2 ^ (cashW H'' + 1) ≤ 2 ^ (cashW H - d + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hstep : 2 ^ (cashW H - d + 1) + d ≤ 2 ^ (cashW H) + 1 :=
    two_pow_bound_step (cashW H) d hd_pos (by omega)
  omega

/-! ## Section 7: Theorem 4 — Sharpness via Extremal Power-of-2 Families -/

/-- `pow2List w` is `[2^(w-1), 2^(w-2), ..., 2, 1]`. -/
def pow2List : Nat → List Nat
  | 0 => []
  | w + 1 => 2 ^ w :: pow2List w

/-- `extremalP w` is `[]` for `w = 0`, and `(2^w - 1) :: pow2List w` for `w ≥ 1`. -/
def extremalP : Nat → List Nat
  | 0 => []
  | w + 1 => (2 ^ (w + 1) - 1) :: pow2List (w + 1)

theorem heapSum_pow2List (w : Nat) : heapSum (pow2List w) = 2 ^ w - 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [pow2List, heapSum, ih, Nat.pow_succ]
    have := Nat.two_pow_pos w
    omega

theorem nimSum_pow2List (w : Nat) : nimSum (pow2List w) = 2 ^ w - 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [pow2List, nimSum, ih]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    have hlt1 : 2 ^ w - 1 < 2 ^ w := by have := Nat.two_pow_pos w; omega
    have hpow_sub : ∀ k j, (2 ^ k - 1).testBit j = decide (j < k) := by
      intro k j
      induction k generalizing j with
      | zero => simp
      | succ k ihk =>
        cases j with
        | zero =>
          rw [Nat.testBit_zero]
          have h1 : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
          rw [h1]; simp
        | succ j =>
          rw [Nat.testBit_succ]
          have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
            rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
          rw [hdiv, ihk j]
          simp
    rw [hpow_sub w i, hpow_sub (w + 1) i, Nat.testBit_two_pow]
    by_cases h1 : i < w
    · have h2 : w ≠ i := by omega
      have h3 : i < w + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : w = i
      · subst h2; simp
      · have h3 : ¬ (i < w + 1) := by omega
        simp [h1, h2, h3]

theorem heapSum_extremalP (w : Nat) : heapSum (extremalP w) = 2 ^ (w + 1) - 2 := by
  cases w with
  | zero => rfl
  | succ w =>
    simp only [extremalP, heapSum, heapSum_pow2List, Nat.pow_succ]
    have := Nat.two_pow_pos w
    omega

theorem nimSum_extremalP (w : Nat) : nimSum (extremalP w) = 0 := by
  cases w with
  | zero => rfl
  | succ w =>
    simp only [extremalP, nimSum, nimSum_pow2List, Nat.xor_self]

/-- In `pow2List (w + 1)`, every winning move MUST reduce the leading pile `2^w` to `2^w - 1`. -/
private theorem pow2List_unique_winMove (w : Nat) {H'' : List Nat} {d : Nat}
    (hwin : WinMove (pow2List (w + 1)) H'' d) :
    d = 1 ∧ H'' = (2 ^ w - 1) :: pow2List w := by
  rcases hwin with ⟨⟨pre, a, post, a', hEq, hH'', hlt, rfl⟩, hP''⟩
  have hnim_all : nimSum (pow2List (w + 1)) = 2 ^ (w + 1) - 1 := nimSum_pow2List (w + 1)
  cases pre with
  | nil =>
    simp only [pow2List, List.nil_append, List.cons.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    rw [hH''] at hP''
    simp only [List.nil_append, nimSum, nimSum_pow2List] at hP''
    have ha' : a' = 2 ^ w - 1 := by
      apply xor_right_cancel (c := 2 ^ w - 1)
      rw [Nat.xor_self]; exact hP''
    subst ha'
    have := Nat.two_pow_pos w
    exact ⟨by omega, by simp [hH'']⟩
  | cons x pre' =>
    -- Impossible: `a` is strictly smaller than `2^w`, while `2^w` remains in `pre`,
    -- so `nimSum (pre ++ a' :: post)` has bit `w` set to true and cannot be 0!
    simp only [pow2List, List.cons_append, List.cons.injEq] at hEq
    rcases hEq with ⟨rfl, ht⟩
    have hsum_tail : heapSum (pre' ++ a' :: post) < 2 ^ w := by
      have hm_tail : Move (pow2List w) (pre' ++ a' :: post) (a - a') :=
        ⟨pre', a, post, a', ht, rfl, hlt, rfl⟩
      have hlt_s := move_sum_lt hm_tail
      rw [heapSum_pow2List] at hlt_s
      have := Nat.two_pow_pos w
      omega
    have hnim_tail : nimSum (pre' ++ a' :: post) < 2 ^ w :=
      Nat.lt_of_le_of_lt (nimSum_le_heapSum _) hsum_tail
    rw [hH''] at hP''
    simp only [List.cons_append, nimSum] at hP''
    have hbit := congrArg (fun n => n.testBit w) hP''
    rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_lt_two_pow hnim_tail] at hbit
    simp at hbit

/-- Adding a zero pile does not change `cashW`. -/
theorem cashW_zero_cons (H : List Nat) : cashW (0 :: H) = cashW H := by
  induction hS : heapSum H using Nat.strongRecOn generalizing H with
  | ind S ih =>
    by_cases h0 : heapSum H = 0
    · have h0' : heapSum (0 :: H) = 0 := by simp [heapSum, h0]
      rw [cashW_eq_zero_of_sum_zero h0, cashW_eq_zero_of_sum_zero h0']
    · by_cases hP : nimSum H = 0
      · have hP' : nimSum (0 :: H) = 0 := by simp [nimSum, hP]
        have hpos : 0 < heapSum H := Nat.pos_of_ne_zero h0
        have hpos' : 0 < heapSum (0 :: H) := by simp [heapSum]; exact hpos
        have hle1 : cashW (0 :: H) ≤ cashW H := by
          rcases exists_opt_loser_move hpos hP with ⟨H', r, ⟨pre, a, post, a', h1, h2, hlt, hr⟩, hEq⟩
          have hm' : Move (0 :: H) (0 :: H') r :=
            ⟨0 :: pre, a, post, a', by simp [h1], by simp [h2], hlt, hr⟩
          have hstep := cashW_le_of_move hP' hm'
          have hlt' : heapSum H' < S := by
            have := move_sum_lt ⟨pre, a, post, a', h1, h2, hlt, hr⟩; omega
          rw [ih (heapSum H') hlt' H' rfl] at hstep
          omega
        have hle2 : cashW H ≤ cashW (0 :: H) := by
          rcases exists_opt_loser_move hpos' hP' with ⟨H', r, ⟨pre, a, post, a', h1, h2, hlt, hr⟩, hEq⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, _⟩; omega
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, h1'⟩
            have hm : Move H (pre' ++ a' :: post) r := ⟨pre', a, post, a', h1', rfl, hlt, hr⟩
            have hstep := cashW_le_of_move hP hm
            have hlt' : heapSum (pre' ++ a' :: post) < S := by
              have := move_sum_lt hm; omega
            have heq_rec := ih (heapSum (pre' ++ a' :: post)) hlt' (pre' ++ a' :: post) rfl
            rw [h2] at hEq
            simp only [List.cons_append] at hEq
            omega
        omega
      · have hN' : nimSum (0 :: H) ≠ 0 := by simp [nimSum, hP]
        have hle1 : cashW H ≤ cashW (0 :: H) := by
          rcases exists_opt_winner_move hP with ⟨H', r, ⟨⟨pre, a, post, a', h1, h2, hlt, hr⟩, hP1⟩, hEq⟩
          have hw' : WinMove (0 :: H) (0 :: H') r :=
            ⟨⟨0 :: pre, a, post, a', by simp [h1], by simp [h2], hlt, hr⟩, by simp [nimSum, hP1]⟩
          have hstep := le_cashW_of_winMove hN' hw'
          have hlt' : heapSum H' < S := by
            have := move_sum_lt ⟨pre, a, post, a', h1, h2, hlt, hr⟩; omega
          rw [ih (heapSum H') hlt' H' rfl] at hstep
          omega
        have hle2 : cashW (0 :: H) ≤ cashW H := by
          rcases exists_opt_winner_move hN' with ⟨H', r, ⟨⟨pre, a, post, a', h1, h2, hlt, hr⟩, hP1⟩, hEq⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, _⟩; omega
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, h1'⟩
            rw [h2] at hP1 hEq
            simp only [List.cons_append, nimSum, Nat.zero_xor] at hP1
            have hw : WinMove H (pre' ++ a' :: post) r :=
              ⟨⟨pre', a, post, a', h1', rfl, hlt, hr⟩, hP1⟩
            have hstep := le_cashW_of_winMove hP hw
            have hlt' : heapSum (pre' ++ a' :: post) < S := by
              have := move_sum_lt hw.1; omega
            have heq_rec := ih (heapSum (pre' ++ a' :: post)) hlt' (pre' ++ a' :: post) rfl
            simp only [List.cons_append] at hEq
            omega
        omega

/--
  Theorem 4 (Exact Values for Extremal Power-of-2 Families — Sharpness of Theorem 3):
  For every w ≥ 0:
    cashW (extremalP w) = w  and  cashV (extremalP w) = 2^(w+1) - 2 - w.
  For every w ≥ 1:
    cashW (pow2List w)  = w  and  cashV (pow2List w)  = 2^w - 1 - w.
-/
theorem cashW_extremalP_and_N (w : Nat) :
    cashW (extremalP w) = w ∧ (w ≥ 1 → cashW (pow2List w) = w) := by
  induction w with
  | zero =>
    constructor
    · exact cashW_eq_zero_of_sum_zero rfl
    · intro h; omega
  | succ w ih =>
    have hN : nimSum (pow2List (w + 1)) ≠ 0 := by
      rw [nimSum_pow2List]
      have := Nat.two_pow_pos w
      rw [Nat.pow_succ]; omega
    -- Step 1: prove cashW (pow2List (w + 1)) = w + 1
    have hW_N : cashW (pow2List (w + 1)) = w + 1 := by
      have hge : w + 1 ≤ cashW (pow2List (w + 1)) := by
        have hbd := heapSum_le_pow_cashW_N (pow2List (w + 1)) hN
        rw [heapSum_pow2List] at hbd
        have hpos := Nat.two_pow_pos (w + 1)
        have hpow : 2 ^ (w + 1) ≤ 2 ^ cashW (pow2List (w + 1)) := by omega
        exact Nat.le_of_not_lt fun hlt' => by
          have hstrict : 2 ^ cashW (pow2List (w + 1)) < 2 ^ (w + 1) :=
            Nat.pow_lt_pow_right (by decide) hlt'
          omega
      have hle : cashW (pow2List (w + 1)) ≤ w + 1 := by
        rcases exists_opt_winner_move hN with ⟨H'', d, hwin, hEq⟩
        rcases pow2List_unique_winMove w hwin with ⟨rfl, rfl⟩
        rw [hEq]
        cases w with
        | zero =>
          have h0 : heapSum ((2 ^ 0 - 1) :: pow2List 0) = 0 := rfl
          rw [cashW_eq_zero_of_sum_zero h0]; omega
        | succ w' =>
          have hEqP : (2 ^ (w' + 1) - 1) :: pow2List (w' + 1) = extremalP (w' + 1) := rfl
          rw [hEqP, ih.1]
          omega
      omega
    -- Step 2: prove cashW (extremalP (w + 1)) = w + 1
    have hW_P : cashW (extremalP (w + 1)) = w + 1 := by
      have hge : w + 1 ≤ cashW (extremalP (w + 1)) := by
        have hbd := heapSum_le_pow_cashW_P (extremalP (w + 1)) (nimSum_extremalP (w + 1))
        rw [heapSum_extremalP] at hbd
        have hpos := Nat.two_pow_pos (w + 1)
        have hpow : 2 ^ (w + 2) ≤ 2 ^ (cashW (extremalP (w + 1)) + 1) := by
          rw [Nat.pow_succ] at hbd ⊢; omega
        have hlt_le : w + 2 ≤ cashW (extremalP (w + 1)) + 1 :=
          Nat.le_of_not_lt fun hlt' => by
            have hstrict : 2 ^ (cashW (extremalP (w + 1)) + 1) < 2 ^ (w + 2) :=
              Nat.pow_lt_pow_right (by decide) hlt'
            omega
        omega
      have hle : cashW (extremalP (w + 1)) ≤ w + 1 := by
        have hpos : 0 < 2 ^ (w + 1) - 1 := by
          have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega
        have hm : Move (extremalP (w + 1)) (0 :: pow2List (w + 1)) (2 ^ (w + 1) - 1) :=
          ⟨[], 2 ^ (w + 1) - 1, pow2List (w + 1), 0, rfl, rfl, hpos, by omega⟩
        have hstep := cashW_le_of_move (nimSum_extremalP (w + 1)) hm
        rw [cashW_zero_cons, hW_N] at hstep
        exact hstep
      omega
    exact ⟨hW_P, fun _ => hW_N⟩

theorem cashW_extremalP (w : Nat) : cashW (extremalP w) = w :=
  (cashW_extremalP_and_N w).1

theorem cashV_extremalP (w : Nat) : cashV (extremalP w) = 2 ^ (w + 1) - 2 - w := by
  unfold cashV
  rw [heapSum_extremalP, cashW_extremalP]

theorem cashW_extremalN (w : Nat) (hw : w ≥ 1) : cashW (pow2List w) = w :=
  (cashW_extremalP_and_N w).2 hw

theorem cashV_extremalN (w : Nat) (hw : w ≥ 1) : cashV (pow2List w) = 2 ^ w - 1 - w := by
  unfold cashV
  rw [heapSum_pow2List, cashW_extremalN w hw]

/-! ## Section 8: Theorem 5 — Exact Closed-Form for the Infinite 3-Pile Family [1, 2k, 2k+1] -/

private theorem xor_one_even (k : Nat) : 1 ^^^ (2 * k) = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k + 1) % 2 = 1 := by omega
    simp [h1, h2]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]

private theorem xor_one_odd (k : Nat) : 1 ^^^ (2 * k + 1) = 2 * k := by
  have := congrArg (1 ^^^ ·) (xor_one_even k)
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  exact this.symm

theorem nimSum_three_one (k : Nat) : nimSum [1, 2 * k, 2 * k + 1] = 0 := by
  simp only [nimSum, Nat.xor_zero]
  rw [← Nat.xor_assoc, xor_one_even, Nat.xor_self]

/-- Swap of the last two elements preserves `cashW` (needed for `[1, 2j+1, 2j]` vs `[1, 2j, 2j+1]`). -/
private theorem cashW_perm_two (a b c : Nat) : cashW [a, b, c] = cashW [a, c, b] := by
  -- Prove symmetrically for all triples by strong induction on a + b + c
  suffices h : ∀ S a b c, a + b + c = S → cashW [a, b, c] ≤ cashW [a, c, b] by
    exact Nat.le_antisymm (h (a + b + c) a b c rfl) (h (a + b + c) a c b (by omega))
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro a b c hS
    by_cases h0 : a + b + c = 0
    · have h1 : heapSum [a, b, c] = 0 := by simp [heapSum]; omega
      have h2 : heapSum [a, c, b] = 0 := by simp [heapSum]; omega
      rw [cashW_eq_zero_of_sum_zero h1, cashW_eq_zero_of_sum_zero h2]
      exact Nat.le_refl 0
    · have hnim : nimSum [a, b, c] = nimSum [a, c, b] := by
        simp only [nimSum, Nat.xor_zero, Nat.xor_comm b c]
      by_cases hP : nimSum [a, b, c] = 0
      · have hP2 : nimSum [a, c, b] = 0 := by rw [← hnim]; exact hP
        have hpos2 : 0 < heapSum [a, c, b] := by simp [heapSum]; omega
        rcases exists_opt_loser_move hpos2 hP2 with ⟨H', r, ⟨pre, x, post, x', h1, h2, hlt, hr⟩, hEq⟩
        rw [hEq]
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hm : Move [a, b, c] [x', b, c] r := ⟨[], a, [b, c], x', rfl, rfl, hlt, hr⟩
          have hstep := cashW_le_of_move hP hm
          have hrec := ih (x' + b + c) (by omega) x' b c rfl
          rw [h2]; simp only [List.nil_append]; omega
        | cons u pre1 =>
          cases pre1 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩
            have hm : Move [a, b, c] [a, b, x'] r := ⟨[a, b], c, [], x', rfl, rfl, hlt, hr⟩
            have hstep := cashW_le_of_move hP hm
            have hrec := ih (a + b + x') (by omega) a b x' rfl
            rw [h2]; simp only [List.cons_append, List.nil_append]; omega
          | cons v pre2 =>
            cases pre2 with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
              have hm : Move [a, b, c] [a, x', c] r := ⟨[a], b, [c], x', rfl, rfl, hlt, hr⟩
              have hstep := cashW_le_of_move hP hm
              have hrec := ih (a + x' + c) (by omega) a x' c rfl
              rw [h2]; simp only [List.cons_append, List.nil_append]; omega
            | cons w pre3 =>
              simp only [List.cons_append, List.cons.injEq] at h1
              rcases h1 with ⟨_, _, _, hnil⟩; cases pre3 <;> simp at hnil
      · have hN2 : nimSum [a, c, b] ≠ 0 := by rw [← hnim]; exact hP
        rcases exists_opt_winner_move hP with ⟨H', r, ⟨⟨pre, x, post, x', h1, h2, hlt, hr⟩, hP'⟩, hEq⟩
        rw [hEq]
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rw [h2] at hP' ⊢
          simp only [List.nil_append] at hP' ⊢
          have hP'' : nimSum [x', c, b] = 0 := by
            simpa [nimSum, Nat.xor_zero, Nat.xor_comm c b] using hP'
          have hw : WinMove [a, c, b] [x', c, b] r := ⟨⟨[], a, [c, b], x', rfl, rfl, hlt, hr⟩, hP''⟩
          have hstep := le_cashW_of_winMove hN2 hw
          have hrec := ih (x' + b + c) (by omega) x' b c rfl
          omega
        | cons u pre1 =>
          cases pre1 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩
            rw [h2] at hP' ⊢
            simp only [List.cons_append, List.nil_append] at hP' ⊢
            have hP'' : nimSum [a, c, x'] = 0 := by
              simpa [nimSum, Nat.xor_zero, Nat.xor_comm c x'] using hP'
            have hw : WinMove [a, c, b] [a, c, x'] r := ⟨⟨[a, c], b, [], x', rfl, rfl, hlt, hr⟩, hP''⟩
            have hstep := le_cashW_of_winMove hN2 hw
            have hrec := ih (a + x' + c) (by omega) a x' c rfl
            omega
          | cons v pre2 =>
            cases pre2 with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
              rw [h2] at hP' ⊢
              simp only [List.cons_append, List.nil_append] at hP' ⊢
              have hP'' : nimSum [a, x', b] = 0 := by
                simpa [nimSum, Nat.xor_zero, Nat.xor_comm x' b] using hP'
              have hw : WinMove [a, c, b] [a, x', b] r := ⟨⟨[a], c, [b], x', rfl, rfl, hlt, hr⟩, hP''⟩
              have hstep := le_cashW_of_winMove hN2 hw
              have hrec := ih (a + b + x') (by omega) a b x' rfl
              omega
            | cons w pre3 =>
              simp only [List.cons_append, List.cons.injEq] at h1
              rcases h1 with ⟨_, _, _, hnil⟩; cases pre3 <;> simp at hnil

/--
  Theorem 5 (Exact Closed-Form for the Infinite 3-Pile Family [1, 2k, 2k+1]):
  For every k ≥ 0:
    cashW [1, 2*k, 2*k+1] = k + 1   and   cashV [1, 2*k, 2*k+1] = 3*k + 1.
-/
theorem cashW_three_one (k : Nat) : cashW [1, 2 * k, 2 * k + 1] = k + 1 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      have hP : nimSum [1, 0, 1] = 0 := nimSum_three_one 0
      have hle : cashW [1, 0, 1] ≤ 1 := by
        have := cashW_le_half_sum [1, 0, 1] hP
        simp [heapSum] at this; omega
      have hge : 1 ≤ cashW [1, 0, 1] := by
        have hbd := heapSum_le_pow_cashW_P [1, 0, 1] hP
        simp [heapSum] at hbd
        exact Nat.le_of_not_lt fun hc => by
          have hc0 : cashW [1, 0, 1] = 0 := by omega
          rw [hc0] at hbd; omega
      simpa using (Nat.le_antisymm hle hge)
    | succ k' =>
      let k := k' + 1
      have hP : nimSum [1, 2 * k, 2 * k + 1] = 0 := nimSum_three_one k
      -- Upper bound: Loser moves 2k+1 → 2k-2, leaving [1, 2k, 2k-2]
      have hle : cashW [1, 2 * k, 2 * k + 1] ≤ k + 1 := by
        have hm : Move [1, 2 * k, 2 * k + 1] [1, 2 * k, 2 * k'] 3 :=
          ⟨[1, 2 * k], 2 * k + 1, [], 2 * k', rfl, rfl, by omega, by omega⟩
        have hstep := cashW_le_of_move hP hm
        have hN' : nimSum [1, 2 * k, 2 * k'] ≠ 0 := nimSum_move_ne_zero hP hm
        rcases exists_opt_winner_move hN' with ⟨H'', d, ⟨⟨pre, x, post, x', h1, h2, hlt, hr⟩, hP''⟩, hEq⟩
        -- Analyze the unique winning move from [1, 2*k, 2*k']
        cases pre with
        | nil =>
          -- Cannot reduce 1 → 0 since 2*k ^^^ 2*k' ≠ 0
          simp only [List.nil_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          rw [h2] at hP''
          have hx'0 : x' = 0 := by omega
          subst hx'0
          simp only [List.nil_append, nimSum, Nat.xor_zero, Nat.zero_xor] at hP''
          have heq : 2 * k = 2 * k' := by
            apply xor_right_cancel (c := 2 * k'); rw [Nat.xor_self]; exact hP''
          omega
        | cons u pre1 =>
          cases pre1 with
          | nil =>
            -- Winner reduces 2*k → x' with 1 ^^^ x' ^^^ 2*k' = 0, so x' = 2*k' + 1, d = 1!
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩
            rw [h2] at hP'' hEq
            simp only [List.cons_append, List.nil_append, nimSum, Nat.xor_zero] at hP''
            have hx' : x' = 2 * k' + 1 := by
              rw [← Nat.xor_assoc] at hP''
              have h1x : 1 ^^^ x' = 2 * k' := by
                apply xor_right_cancel (c := 2 * k'); rw [Nat.xor_self]; exact hP''
              have := congrArg (1 ^^^ ·) h1x
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, xor_one_even] at this
              exact this
            subst hx'
            have hd1 : d = 1 := by omega
            have hperm : cashW [1, 2 * k' + 1, 2 * k'] = cashW [1, 2 * k', 2 * k' + 1] :=
              cashW_perm_two 1 (2 * k' + 1) (2 * k')
            have hrec := ih k' (by omega)
            simp only [List.cons_append, List.nil_append] at hEq
            omega
          | cons v pre2 =>
            cases pre2 with
            | nil =>
              -- Cannot reduce 2*k' → x' < 2*k' since 1 ^^^ 2*k = 2*k + 1 > 2*k'
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
              rw [h2] at hP''
              simp only [List.cons_append, List.nil_append, nimSum, Nat.xor_zero] at hP''
              rw [← Nat.xor_assoc, xor_one_even] at hP''
              have hx' : x' = 2 * k + 1 := by
                apply xor_left_cancel (c := 2 * k + 1); rw [Nat.xor_self]; exact hP''
              omega
            | cons w pre3 =>
              simp only [List.cons_append, List.cons.injEq] at h1
              rcases h1 with ⟨_, _, _, hnil⟩; cases pre3 <;> simp at hnil
      -- Lower bound: for every move of Loser from [1, 2*k, 2*k+1], Winner gets ≥ k + 1
      have hge : k + 1 ≤ cashW [1, 2 * k, 2 * k + 1] := by
        have hpos : 0 < heapSum [1, 2 * k, 2 * k + 1] := by simp [heapSum]; omega
        rcases exists_opt_loser_move hpos hP with ⟨H', r, hm, hW_eq⟩
        have hN' : nimSum H' ≠ 0 := nimSum_move_ne_zero hP hm
        rcases hm with ⟨pre, x, post, x', h1, h2, hlt, hr⟩
        cases pre with
        | nil =>
          -- Case 1: Loser reduces 1 → 0, leaving [0, 2k, 2k+1]. Winner moves 2k+1 → 2k (d=1) to [0, 2k, 2k]
          simp only [List.nil_append, List.cons.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hx'0 : x' = 0 := by omega
          subst hx'0
          have hw : WinMove [0, 2 * k, 2 * k + 1] [0, 2 * k, 2 * k] 1 :=
            ⟨⟨[0, 2 * k], 2 * k + 1, [], 2 * k, rfl, rfl, by omega, by omega⟩,
             by simp [nimSum, Nat.xor_self]⟩
          rw [h2] at hN' hW_eq
          simp only [List.nil_append] at hN' hW_eq
          have hstep := le_cashW_of_winMove hN' hw
          rw [cashW_zero_cons, cashW_two_equal] at hstep
          omega
        | cons u pre1 =>
          cases pre1 with
          | nil =>
            -- Case 2: Loser reduces 2*k → y < 2*k, leaving [1, y, 2*k+1].
            -- Winner reduces 2*k+1 → 1 ^^^ y, landing in [1, y, 1 ^^^ y].
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
            rcases h1 with ⟨rfl, rfl, rfl⟩
            rw [h2] at hN' hW_eq
            simp only [List.cons_append, List.nil_append] at hN' hW_eq
            let j := x' / 2
            have hj : j < k := by omega
            rcases Nat.mod_two_eq_zero_or_one x' with hmod | hmod
            · have hx'eq : x' = 2 * j := by omega
              rw [hx'eq] at hN' hW_eq
              have hw : WinMove [1, 2 * j, 2 * k + 1] [1, 2 * j, 2 * j + 1] (2 * k - 2 * j) :=
                ⟨⟨[1, 2 * j], 2 * k + 1, [], 2 * j + 1, rfl, rfl, by omega, by omega⟩,
                 nimSum_three_one j⟩
              have hstep := le_cashW_of_winMove hN' hw
              have hrec := ih j hj
              omega
            · have hx'eq : x' = 2 * j + 1 := by omega
              rw [hx'eq] at hN' hW_eq
              have hw : WinMove [1, 2 * j + 1, 2 * k + 1] [1, 2 * j + 1, 2 * j] (2 * k + 1 - 2 * j) :=
                ⟨⟨[1, 2 * j + 1], 2 * k + 1, [], 2 * j, rfl, rfl, by omega, by omega⟩,
                 by simp only [nimSum, Nat.xor_zero, ← Nat.xor_assoc, xor_one_odd, Nat.xor_self]⟩
              have hstep := le_cashW_of_winMove hN' hw
              rw [cashW_perm_two 1 (2 * j + 1) (2 * j)] at hstep
              have hrec := ih j hj
              omega
          | cons v pre2 =>
            cases pre2 with
            | nil =>
              -- Case 3: Loser reduces 2*k+1 → z ≤ 2*k, leaving [1, 2*k, z].
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at h1
              rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
              rw [h2] at hN' hW_eq
              simp only [List.cons_append, List.nil_append] at hN' hW_eq
              by_cases hz : x' = 2 * k
              · subst hz
                have hw : WinMove [1, 2 * k, 2 * k] [0, 2 * k, 2 * k] 1 :=
                  ⟨⟨[], 1, [2 * k, 2 * k], 0, rfl, rfl, by omega, by omega⟩,
                   by simp [nimSum, Nat.xor_self]⟩
                have hstep := le_cashW_of_winMove hN' hw
                rw [cashW_zero_cons, cashW_two_equal] at hstep
                omega
              · let j := x' / 2
                have hj : j < k := by omega
                rcases Nat.mod_two_eq_zero_or_one x' with hmod | hmod
                · have hx'eq : x' = 2 * j := by omega
                  rw [hx'eq] at hN' hW_eq
                  have hw : WinMove [1, 2 * k, 2 * j] [1, 2 * j + 1, 2 * j] (2 * k - (2 * j + 1)) :=
                    ⟨⟨[1], 2 * k, [2 * j], 2 * j + 1, rfl, rfl, by omega, rfl⟩,
                     by simp only [nimSum, Nat.xor_zero, ← Nat.xor_assoc, xor_one_odd, Nat.xor_self]⟩
                  have hstep := le_cashW_of_winMove hN' hw
                  rw [cashW_perm_two 1 (2 * j + 1) (2 * j)] at hstep
                  have hrec := ih j hj
                  omega
                · have hx'eq : x' = 2 * j + 1 := by omega
                  rw [hx'eq] at hN' hW_eq
                  have hw : WinMove [1, 2 * k, 2 * j + 1] [1, 2 * j, 2 * j + 1] (2 * k - 2 * j) :=
                    ⟨⟨[1], 2 * k, [2 * j + 1], 2 * j, rfl, rfl, by omega, rfl⟩,
                     nimSum_three_one j⟩
                  have hstep := le_cashW_of_winMove hN' hw
                  have hrec := ih j hj
                  omega
            | cons w pre3 =>
              simp only [List.cons_append, List.cons.injEq] at h1
              rcases h1 with ⟨_, _, _, hnil⟩; cases pre3 <;> simp at hnil
      exact Nat.le_antisymm hle hge

theorem cashV_three_one (k : Nat) : cashV [1, 2 * k, 2 * k + 1] = 3 * k + 1 := by
  unfold cashV
  rw [cashW_three_one]
  simp [heapSum]
  omega

end CashNim

#print axioms CashNim.cashW_le_half_sum
#print axioms CashNim.cashV_ge_half_sum
#print axioms CashNim.cashW_paired
#print axioms CashNim.cashV_paired
#print axioms CashNim.heapSum_le_pow_cashW_P
#print axioms CashNim.heapSum_le_pow_cashW_N
#print axioms CashNim.cashW_extremalP
#print axioms CashNim.cashV_extremalP
#print axioms CashNim.cashW_extremalN
#print axioms CashNim.cashV_extremalN
#print axioms CashNim.cashW_three_one
#print axioms CashNim.cashV_three_one
