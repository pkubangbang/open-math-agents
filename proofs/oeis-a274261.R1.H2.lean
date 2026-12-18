import OMAReductions.R_oeis_a274261_R1
import Mathlib

/-!
# H2 of the reduction R1 for oeis-a274261

Statement formalization by @scipher888, reduction by @follperson.
This step proves the finite obstruction: whenever the greedy construction skips an integer `k`,
some prime `q ≤ k+1` has already met every residue class other than `k`'s among the first `k+1`
terms of A135311.

Only the defining invariant of `a135311` is used: after the prefix `a(0), ..., a(n)` every prime
has an untouched residue class (the `sInf` condition of the definition), and the greedy step never
breaks it.
-/

/-!
`k` is admissible after the prefix `a(0), ..., a(n)`: `k` is above the last term and every prime
keeps a residue untouched by the extended prefix.
-/
def Allowed (n k : ℕ) : Prop :=
  OMA.S_oeis_a274261.a135311 n < k ∧ ∀ p : ℕ, Nat.Prime p → ∃ r : ZMod p,
    (∀ i : Fin (n + 1), (OMA.S_oeis_a274261.a135311 i.val : ZMod p) ≠ r) ∧ (k : ZMod p) ≠ r

/-!
The prefix `a(0), ..., a(n)` omits a residue class at every prime.
-/
def Prefix (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p →
  ∃ r : ZMod p, ∀ i : Fin (n + 1), (OMA.S_oeis_a274261.a135311 i.val : ZMod p) ≠ r

/-!
The factorial step always stays admissible, so the step set is never empty.
-/
theorem available_of_prefix (n : ℕ) (h : Prefix n) :
    Allowed n (OMA.S_oeis_a274261.a135311 n + (n + 2).factorial) := by
  classical
  refine ⟨Nat.lt_add_of_pos_right (Nat.factorial_pos _), ?_⟩
  intro p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hsmall : p ≤ n + 2
  · obtain ⟨r, hr⟩ := h p hp
    refine ⟨r, hr, ?_⟩
    have hz : ((n + 2).factorial : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hp.pos hsmall)
    simpa only [Nat.cast_add, hz, add_zero] using hr ⟨n, by omega⟩
  · let S : Finset (ZMod p) := insert (↑(OMA.S_oeis_a274261.a135311 n + (n + 2).factorial))
      (Finset.univ.image (fun i : Fin (n + 1) => (OMA.S_oeis_a274261.a135311 i.val : ZMod p)))
    have hc : S.card < p := by
      have h1 := Finset.card_insert_le (↑(OMA.S_oeis_a274261.a135311 n + (n + 2).factorial))
        (Finset.univ.image (fun i : Fin (n + 1) => (OMA.S_oeis_a274261.a135311 i.val : ZMod p)))
      have h2 := Finset.card_image_le (s := Finset.univ)
        (f := fun i : Fin (n + 1) => (OMA.S_oeis_a274261.a135311 i.val : ZMod p))
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      dsimp [S]
      omega
    have hne : S ≠ Finset.univ := by
      intro he
      have : S.card = p := by rw [he, Finset.card_univ, ZMod.card]
      omega
    obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ S := by
      by_contra hn
      apply hne
      ext r
      simp only [Finset.mem_univ, iff_true]
      by_contra hr
      exact hn ⟨r, hr⟩
    refine ⟨r, ?_, ?_⟩
    · intro i hi
      apply hr
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    · intro he
      apply hr
      simpa only [← he] using (Finset.mem_insert_self
        (↑(OMA.S_oeis_a274261.a135311 n + (n + 2).factorial) : ZMod p)
        (Finset.univ.image (fun i : Fin (n + 1) => (OMA.S_oeis_a274261.a135311 i.val : ZMod p))))

/-!
The defining `sInf` of the greedy step: the chosen term is the least admissible successor.
-/
theorem chosen_spec (n : ℕ) (h : Prefix n) :
    IsLeast {k | Allowed n k} (OMA.S_oeis_a274261.a135311 (n + 1)) := by
  rw [OMA.S_oeis_a274261.a135311]
  change IsLeast {k | Allowed n k} (sInf {k | Allowed n k})
  exact isLeast_csInf ⟨_, available_of_prefix n h⟩

/-!
The prefix keeps a missing residue class at every prime, and the next term is the least admissible
successor of that prefix.
-/
theorem prefix_and_chosen : ∀ n : ℕ, Prefix n ∧
    IsLeast {k | Allowed n k} (OMA.S_oeis_a274261.a135311 (n + 1)) := by
  intro n
  induction n with
  | zero =>
    have h : Prefix 0 := by
      intro p hp
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Fact p.Prime := ⟨hp⟩
      refine ⟨1, ?_⟩
      intro i
      simp [OMA.S_oeis_a274261.a135311]
    exact ⟨h, chosen_spec 0 h⟩
  | succ m ih =>
    have h : Prefix (m + 1) := by
      intro p hp
      have hmem := (chosen_spec m ih.1).1
      have hall : Allowed m (OMA.S_oeis_a274261.a135311 (m + 1)) := hmem
      obtain ⟨r, hr, hlast⟩ := hall.2 p hp
      refine ⟨r, ?_⟩
      intro i
      by_cases hi : i.val < m + 1
      · exact hr ⟨i.val, hi⟩
      · have he : i.val = m + 1 := by omega
        simpa only [he] using hlast
    exact ⟨h, chosen_spec (m + 1) h⟩

/-!
The chosen step is admissible.
-/
theorem chosen_mem (n : ℕ) : Allowed n (OMA.S_oeis_a274261.a135311 (n + 1)) := by
  have hmem : OMA.S_oeis_a274261.a135311 (n + 1) ∈ {k | Allowed n k} := (prefix_and_chosen n).2.1
  exact hmem

/-!
Every prime keeps a missing residue class among any finite prefix.
-/
theorem prefix_admissible (n p : ℕ) (hp : Nat.Prime p) :
    ∃ r : ZMod p, ∀ i : Fin (n + 1), (OMA.S_oeis_a274261.a135311 i.val : ZMod p) ≠ r :=
  (prefix_and_chosen n).1 p hp

/-!
The greedy sequence is strictly increasing.
-/
theorem chosen_lt_succ (n : ℕ) :
    OMA.S_oeis_a274261.a135311 n < OMA.S_oeis_a274261.a135311 (n + 1) :=
  (chosen_mem n).1

/-!
Every term of the greedy sequence dominates its index (it starts at `0` and strictly increases).
-/
theorem le_a135311 (n : ℕ) : n ≤ OMA.S_oeis_a274261.a135311 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (chosen_lt_succ m))

/-!
A finite rejection produces an exhausted prime no larger than `k+1`, which has already met
every residue class other than `k`'s among the first `k+1` terms.
-/
theorem rejection_bounded (n k : ℕ) (hlo : OMA.S_oeis_a274261.a135311 n < k)
    (hhi : k < OMA.S_oeis_a274261.a135311 (n + 1)) :
    ∃ q : ℕ, q.Prime ∧ q ≤ k + 1 ∧
      ∀ t : ZMod q, t ≠ (k : ZMod q) →
        ∃ i : ℕ, i ≤ k ∧ (OMA.S_oeis_a274261.a135311 i : ZMod q) = t := by
  classical
  -- the skipped integer lies above a term of the strictly increasing sequence
  have hnk : n < k := lt_of_le_of_lt (le_a135311 n) hlo
  have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le n) hnk
  have hn : ¬ Allowed n k := by
    intro hall
    exact (Nat.not_le_of_lt hhi) ((prefix_and_chosen n).2.2 hall)
  have no : ¬ ∀ p : ℕ, Nat.Prime p → ∃ r : ZMod p,
      (∀ i : Fin (n + 1), (OMA.S_oeis_a274261.a135311 i.val : ZMod p) ≠ r) ∧ (k : ZMod p) ≠ r :=
    fun h => hn ⟨hlo, h⟩
  -- the negation of admissibility at `q`: every residue the prefix omits is `k`'s own class
  obtain ⟨q, no⟩ := not_forall.1 no
  obtain ⟨hq, no⟩ := (Classical.not_imp.1 no)
  have hno : ∀ r : ZMod q, ¬((∀ i : Fin (n + 1), (OMA.S_oeis_a274261.a135311 i.val : ZMod q) ≠ r) ∧
      (k : ZMod q) ≠ r) := fun r => (not_exists.1 no) r
  -- the negation of admissibility at `q`: every residue the prefix omits is `k`'s own class
  -- (nothing is needed from it for the size bound: the bound below is a pigeonhole argument)
  -- every class other than `k`'s does occur in the prefix, hence among the first `k+1` terms
  have hseen : ∀ t : ZMod q, t ≠ (k : ZMod q) →
      ∃ i : ℕ, i ≤ k ∧ (OMA.S_oeis_a274261.a135311 i : ZMod q) = t := by
    intro t ht
    rcases not_and_or.1 (hno t) with h | h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i.val, by omega, hi⟩
    · exact absurd (not_not.1 h).symm ht
  -- the rejected prime is at most `n+2` by pigeonhole: the `q-1` classes other than `k`'s inject
  -- into the `n+1` indices of the prefix, hence `q ≤ n+2 ≤ k+1`
  have hqb : q ≤ n + 2 := by
    haveI : NeZero q := ⟨hq.ne_zero⟩
    have key : ∀ r : {r : ZMod q // r ≠ (k : ZMod q)},
        ∃ i : ℕ, i ≤ n ∧ (OMA.S_oeis_a274261.a135311 i : ZMod q) = r.1 := by
      intro r
      rcases not_and_or.1 (hno r.1) with h | h
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact ⟨i.val, by omega, hi⟩
      · exact absurd (not_not.1 h).symm r.2
    have hinj : Function.Injective
        (fun r : {r : ZMod q // r ≠ (k : ZMod q)} =>
          (⟨Classical.choose (key r),
            Nat.lt_succ_of_le (Classical.choose_spec (key r)).1⟩ : Fin (n + 1))) := by
      intro x y hxy
      have hx := (Classical.choose_spec (key x)).2
      have hy := (Classical.choose_spec (key y)).2
      refine Subtype.ext ?_
      rw [← hx, ← hy]
      exact congrArg (fun i : Fin (n + 1) => (OMA.S_oeis_a274261.a135311 i.val : ZMod q)) hxy
    have h1 : Fintype.card {r : ZMod q // r ≠ (k : ZMod q)} ≤ n + 1 := by
      have h := Fintype.card_le_of_injective _ hinj
      simpa using h
    have h2 : Fintype.card {r : ZMod q // r ≠ (k : ZMod q)} = q - 1 := by
      rw [Fintype.card_subtype_compl (fun r : ZMod q => r = (k : ZMod q)),
        Fintype.card_subtype_eq, ZMod.card]
    have h3 : 2 ≤ q := hq.two_le
    omega
  have hqk : q ≤ k + 1 := by omega
  exact ⟨q, hq, hqk, hseen⟩

/-!
H2 of the reduction R1: an integer the greedy sequence skips has a prime witness no larger than
`k+1` that already met every residue class other than `k`'s among the first `k+1` terms.
-/
theorem OMA.solution : OMA.R_oeis_a274261_R1.H2 := by
  intro k hk
  classical
  -- `k` is bounded by a term of the sequence, so the first term passing `k` exists
  have hbig : k < OMA.S_oeis_a274261.a135311 (k + 1) :=
    lt_of_le_of_lt (le_a135311 k) (chosen_lt_succ k)
  have hex : ∃ n, k < OMA.S_oeis_a274261.a135311 n := ⟨k + 1, hbig⟩
  set N := Nat.find hex with hN
  have hspec : k < OMA.S_oeis_a274261.a135311 N := Nat.find_spec hex
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · exfalso
      rw [h0] at hspec
      simp only [OMA.S_oeis_a274261.a135311] at hspec
      exact Nat.not_lt_zero k hspec
    · exact hpos
  -- the term before the first one passing `k` is below `k` (`k` itself is skipped)
  have hmin : ¬ k < OMA.S_oeis_a274261.a135311 (N - 1) := Nat.find_min hex (by omega)
  have hlo : OMA.S_oeis_a274261.a135311 (N - 1) < k := by
    rcases Nat.lt_or_ge (OMA.S_oeis_a274261.a135311 (N - 1)) k with hlt | hge
    · exact hlt
    · exfalso
      exact hk ⟨N - 1, le_antisymm (Nat.le_of_not_lt hmin) hge⟩
  obtain ⟨q, hq, hb, hseen⟩ := rejection_bounded (N - 1) k hlo (by
    rw [Nat.sub_add_cancel (Nat.one_le_of_lt hNpos)]
    exact hspec)
  have hnk : N - 1 < k := lt_of_le_of_lt (le_a135311 (N - 1)) hlo
  refine ⟨q, hq, by omega, fun t ht => ?_⟩
  obtain ⟨i, hi, hval⟩ := hseen t ht
  exact ⟨i, by omega, hval⟩
