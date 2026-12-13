import TaylorGalois.PrimeSupplyBudgetGroup

/-!
# Witness primes after a prescribed initial segment

The effective prime supply can be required to have index at least `J`
when `100 * J ≤ n`. For denominators at most 99 this follows from the
size of any witness. For larger denominators the progression starts
after both `J` and `|a|`; its larger step pays for the omitted prefix.
-/

namespace TaylorGalois.PrimeSupply.Budget.Tail
open Finset Nat Reciprocal

variable {a : ℤ} {b C n m r q J : ℕ} {T : Finset ℕ}

/-- A large prime cannot occur in the first one percent of the indices
when the reduced denominator is at most 99. -/
theorem index_lower {p j : ℕ} (hb : b ≤ 99) (ha : 100 * a.natAbs ≤ n)
    (hJ : 100 * J ≤ n) (w : Witness a b n p j) : J ≤ j := by
  obtain ⟨c, hc, he⟩ := w.special
  have hz : a + (b : ℤ) * j ≠ 0 := by
    rw [he]
    exact mul_ne_zero (fun h ↦ hc (h.symm ▸ dvd_zero _))
      (Int.natCast_ne_zero.mpr w.prime.ne_zero)
  have hp : p ≤ (a + (b : ℤ) * j).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
      (Int.natCast_dvd.mp (by rw [he]; exact dvd_mul_left _ _))
  have hs : (a + (b : ℤ) * j).natAbs ≤ a.natAbs + b * j := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_add_le a ((b : ℤ) * j)
  by_contra! hj
  have hjn := (Nat.mul_le_mul_left 100 hj.le).trans hJ
  have hbj := Nat.mul_le_mul hb hjn
  have := w.large.trans_le (hp.trans hs)
  nlinarith

private def Start (a : ℤ) (b n J t : ℕ) : Prop :=
  ∃ u d g A : ℕ, J ≤ u ∧ 0 < u ∧ 100 * u ≤ n + 800 ∧ ¬t ∣ u ∧
    0 < A ∧ A.Coprime d ∧ 100 ≤ d ∧ 0 < g ∧
    a + (b : ℤ) * u = (g : ℤ) * A ∧ b * t = g * d

private theorem start_two (h : a.natAbs.Coprime b) (hb : 100 ≤ b)
    (ha : 100 * a.natAbs ≤ n) (hJ : 100 * J ≤ n) : Start a b n J 2 := by
  let u := 6 * (max a.natAbs J / 6) + 7
  obtain ⟨A, hA, hc, he⟩ := positive_shift h (by omega) (show a.natAbs ≤ u by omega)
  by_cases h2 : 2 ∣ A
  · obtain ⟨q, hq⟩ := h2
    refine ⟨u, b, 2, q, by omega, by omega, by omega, by omega, by omega, ?_, hb,
      by decide, ?_, Nat.mul_comm ..⟩
    · exact Nat.Coprime.of_dvd_left (by rw [hq]; exact dvd_mul_left _ _) hc
    · rw [he, hq]; simp
  refine ⟨u, b * 2, 1, A, by omega, by omega, by omega, by omega, hA, ?_, by omega,
    by decide, by simp [he], by omega⟩
  exact hc.mul_right (prime_two.coprime_iff_not_dvd.mpr h2).symm

private theorem start_three (h : a.natAbs.Coprime b) (hb : 100 ≤ b)
    (ha : 100 * a.natAbs ≤ n) (hJ : 100 * J ≤ n) : Start a b n J 3 := by
  let u := 6 * (max a.natAbs J / 6) + 7
  have aux (i A : ℕ) (hi : i = u ∨ i = u + 1) (hA : 0 < A) (hc : A.Coprime b)
      (he : a + (b : ℤ) * i = A) (hp : ¬3 ∣ A) : Start a b n J 3 := by
    refine ⟨i, b * 3, 1, A, by omega, by omega, by omega, by omega, hA, ?_, by omega,
      by decide, by simp [he], by omega⟩
    exact hc.mul_right (prime_three.coprime_iff_not_dvd.mpr hp).symm
  obtain ⟨A, hA, hc, he⟩ := positive_shift h (by omega) (show a.natAbs ≤ u by omega)
  by_cases h3 : 3 ∣ A
  · obtain ⟨B, hB, hc', he'⟩ := positive_shift h (by omega) (show a.natAbs ≤ u + 1 by omega)
    apply aux (u + 1) B (.inr rfl) hB hc' he'
    have hba : B = A + b := by
      push_cast at he'
      rw [mul_add, mul_one, ← add_assoc, he] at he'
      omega
    have h₀ := prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h3 hc)
    omega
  exact aux u A (.inl rfl) hA hc he h3

private theorem spread_small {t : ℕ} (hb : 100 ≤ b) (hn : bound a b C ≤ n)
    (ht : 2 ≤ t) (ht' : t ≤ 3) (hr : n / r ≤ n.sqrt)
    (hstart : Start a b n J t) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
      ¬t ∣ j ∧ ¬r ∣ j ∧ j ∉ T ∧ J ≤ j := by
  obtain ⟨u, d, g, A, hJu, hu, hu', hnot, hA, hc, hd, hg, ha, hstep⟩ := hstart
  let L := (n - u) / t
  have hN : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  have he : u + t * L ≤ n := by
    have := Nat.mul_div_le (n - u) t
    unfold L
    omega
  have hL : 809 * n / 500 < 6 * L := by
    have := Nat.mod_add_div (n - u) t
    have := Nat.mod_lt (n - u) (by omega : 0 < t)
    have := Nat.mul_le_mul_right L ht'
    unfold L at *
    omega
  let z := d.minFac
  have hz : z.Prime := minFac_prime (by omega : d ≠ 1)
  have hbig : 2 ^ (809 * n / 500) < d ^ L * z ^ (L !).factorization z := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hL)
    calc
      2 ^ (6 * L) = (2 ^ 6) ^ L := by rw [pow_mul]
      _ ≤ d ^ L := Nat.pow_le_pow_left (by omega) L
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hz.pos _)
  obtain ⟨s, hs, hgood⟩ := Budget.exclude_multiple hN hr hT
  obtain ⟨p, i, -, hi, hp, w⟩ := spread_witness (by omega) hn hA hc (by omega) hu
    (by omega) he hg ha hstep hz (minFac_dvd d) (progression_lower hA) hbig s hs
  obtain ⟨hj, hk, hrj, hout⟩ := hgood _ w.le w.pos hi
  refine ⟨p, _, w, hp, hj, hk, ?_, hrj, hout, by omega⟩
  intro hdiv
  exact hnot (by simpa using Nat.dvd_sub hdiv (dvd_mul_right t i))

private theorem blocks_four (h : a.natAbs.Coprime b) (hb : 100 ≤ b)
    (hn : bound a b C ≤ n) (hJ : 100 * J ≤ n)
    (hm : 2 ≤ m) (h4 : m ≤ 4) (hr : n / r ≤ n.sqrt) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
      ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T ∧ J ≤ j := by
  have ha : 100 * a.natAbs ≤ n := by unfold bound at hn; omega
  obtain ⟨t, ht, ht', htm, hst⟩ :
      ∃ t, 2 ≤ t ∧ t ≤ 3 ∧ t ∣ m ∧ Start a b n J t := by
    by_cases hm3 : m = 3
    · exact ⟨3, by omega, by omega, by omega, start_three h hb ha hJ⟩
    exact ⟨2, by omega, by omega, by omega, start_two h hb ha hJ⟩
  obtain ⟨p, j, w, hp, hj, hk, htj, hrj, hout, hJj⟩ := spread_small hb hn ht ht' hr hst hT
  exact ⟨p, j, w, hp, hj, hk, fun h ↦ htj (htm.trans h), hrj, hout, hJj⟩

private theorem blocks_prime (h : a.natAbs.Coprime b) (hb : 100 ≤ b)
    (hn : bound a b C ≤ n) (hJ : 100 * J ≤ n)
    (hq : 5 ≤ q) (hp : q.Prime) (hqn : q ∣ n) (hr : n / r ≤ n.sqrt)
    (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
      ¬q ∣ j ∧ ¬r ∣ j ∧ j ∉ T ∧ J ≤ j := by
  let u := max a.natAbs J
  let M := n - u
  have ha : a ≠ 0 := fun hz ↦ nonintegral h (by omega) (hz.symm ▸ dvd_zero _)
  have hu : 0 < u := (Int.natAbs_pos.mpr ha).trans_le (le_max_left _ _)
  have hM : 99 * n ≤ 100 * M := by unfold bound at hn; unfold M u; omega
  obtain ⟨A, hA, hc, hcast⟩ := positive_shift h (by omega) (le_max_left a.natAbs J)
  obtain ⟨s, hs, hgood⟩ := Budget.exclude_multiple (by unfold bound at hn; omega) hr hT
  obtain ⟨z, hz, hzd, hbad⟩ := subprogression_contra h (by omega) hn hM hq hp hqn
  obtain ⟨S, hprod, hS⟩ := spread_product (b := b) (a := a) (g := 1) (u := u) (e := 1)
    (m := M) (by omega) hn hA hc (by omega) hu (by decide)
    (by unfold M u; unfold bound at hn; omega) (by decide)
    (by simpa [u] using hcast) (by simp) hz hzd (progression_lower hA) s hs
  by_contra hnot
  apply hbad S hprod
  intro p hpS
  obtain ⟨hl, i, hi, hnoti, w⟩ := hS p hpS
  obtain ⟨hj, hk, hrj, hout⟩ := hgood _ w.le w.pos hnoti
  refine ⟨_, w, ?_⟩
  by_contra hqj
  exact hnot ⟨p, _, w, hl, hj, hk, hqj, hrj, hout, by unfold u; omega⟩

/-- A block-system witness past the initial segment in a large denominator. -/
theorem avoid_block (h : a.natAbs.Coprime b) (hb : 100 ≤ b)
    (hn : bound a b C ≤ n) (hJ : 100 * J ≤ n)
    (hm : 2 ≤ m) (hmr : m ≤ r) (he : m * r = n) (hT : T.card + 2 ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
      ¬m ∣ j ∧ ¬r ∣ j ∧ j ∉ T ∧ J ≤ j := by
  have hr : n / r ≤ n.sqrt := by
    have hs : m ≤ n.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m hmr).trans_eq he)
    rw [← he, Nat.mul_div_cancel _ (by omega : 0 < r), he]
    exact hs
  let q := m.minFac
  have hp : q.Prime := minFac_prime (by omega : m ≠ 1)
  have hqm : q ∣ m := minFac_dvd m
  have hqn : q ∣ n := dvd_trans hqm (by rw [← he]; exact dvd_mul_right _ _)
  obtain ⟨p, j, w, hp', hj, hk, hqj, hrj, hout, hJj⟩ :
      ∃ p j : ℕ, Witness a b n p j ∧ n + C < p ∧ 2 ≤ j ∧ j + 2 ≤ n ∧
        ¬q ∣ j ∧ ¬r ∣ j ∧ j ∉ T ∧ J ≤ j := by
    by_cases h4 : q ≤ 4
    · exact blocks_four h hb hn hJ hp.two_le h4 hr hT
    exact blocks_prime h hb hn hJ (by omega) hp hqn hr hT
  exact ⟨p, j, w, hp', hj, hk, fun hd ↦ hqj (hqm.trans hd), hrj, hout, hJj⟩

/-- A witness past the prefix, avoiding any `sqrt n` prescribed indices. -/
theorem witness_outside (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) (hJ : 100 * J ≤ n) (s : Finset ℕ) (hs : s.card ≤ n.sqrt) :
    ∃ p j : ℕ, n + C < p ∧ j ∉ s ∧ Witness a b n p j ∧ J ≤ j := by
  by_cases hsmall : b ≤ 99
  · obtain ⟨p, j, hp, hj, w⟩ := PrimeSupply.witness_outside h hb hn s hs
    exact ⟨p, j, hp, hj, w, index_lower hsmall (by unfold bound at hn; omega) hJ w⟩
  let u := max a.natAbs J
  let M := n - u
  have ha : a ≠ 0 := fun hz ↦ nonintegral h hb (hz.symm ▸ dvd_zero _)
  have hu : 0 < u := (Int.natAbs_pos.mpr ha).trans_le (le_max_left _ _)
  have hM : 99 * n ≤ 100 * M := by unfold bound at hn; unfold M u; omega
  have hN : 2 ^ 80 ≤ n := by unfold bound at hn; omega
  obtain ⟨A, hA, hc, he⟩ := positive_shift h hb (le_max_left a.natAbs J)
  let z := b.minFac
  have hz : z.Prime := minFac_prime (by omega : b ≠ 1)
  have hbig : 2 ^ (809 * n / 500) < b ^ M * z ^ (M !).factorization z := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show 809 * n / 500 < 2 * M by omega))
    calc
      2 ^ (2 * M) = (2 ^ 2) ^ M := by rw [pow_mul]
      _ ≤ b ^ M := Nat.pow_le_pow_left (by omega) M
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hz.pos _)
  obtain ⟨p, i, -, hi, hp, w⟩ := spread_witness (b := b) (a := a)
    (g := 1) (u := u) (e := 1) (m := M) hb hn hA hc hb hu (by decide)
    (by unfold M u; unfold bound at hn; omega) (by decide)
    (by simpa [u] using he) (by simp) hz (minFac_dvd b) (progression_lower hA) hbig s (by omega)
  exact ⟨p, _, hp, hi, w, by unfold u; omega⟩

end TaylorGalois.PrimeSupply.Budget.Tail

namespace TaylorGalois.Reciprocal
open PrimeSupply Finset Polynomial

variable {a : ℤ} {b c n J : ℕ} {u : ℕ → ℚ} {E : Finset ℕ}

/-- Both effective numerical inertia tests can be performed after an
arbitrary prefix of length at most one percent of the section degree. -/
theorem tests_of_card_after_tail (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b c ≤ n) (hJ : 100 * J ≤ n) (hc : E.card + 2 ≤ n.sqrt) :
    Inertia.Tests (fun j ↦ ∃ p, Witness a b n p j ∧ n + c < p ∧ p ∉ E ∧ J ≤ j) n := by
  by_cases hsmall : b ≤ 99
  · apply (tests_of_card h hb hn hc).mono
    rintro j ⟨p, w, hp, hout⟩
    exact ⟨p, w, hp, hout, Budget.Tail.index_lower hsmall (by unfold bound at hn; omega) hJ w⟩
  obtain ⟨s, hs, hgood⟩ := Budget.indices_of_exclusions a b n E
  have hcard : s.card + 2 ≤ n.sqrt := by omega
  constructor
  · obtain ⟨p, j, w, hp, hj, hk, hd, hout⟩ := Budget.terminal_any h hb hn hcard
    exact ⟨j, hj, hk, hd, p, w, hp, hgood p j w hout, by have := w.le; omega⟩
  · intro m r hm hmr he
    obtain ⟨p, j, w, hp, hj, hk, hmj, hrj, hout, hJj⟩ :=
      Budget.Tail.avoid_block h (by omega) hn hJ hm hmr he hcard
    exact ⟨j, hj, hk, hmj, hrj, p, w, hp, hgood p j w hout, hJj⟩

/-- Effective irreducibility using only witness indices after the prefix. -/
theorem irreducible_of_card_after_tail (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b c ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hJ : 100 * J ≤ n) (hc : E.card + 2 ≤ n.sqrt)
    (hw : ∀ p j, n + c < p → p ∉ E → J ≤ j →
      Witness a b n p j → GoodWeights n p j u) :
    Irreducible ((row a b n u).map (Rat.castHom F)) := by
  obtain ⟨s, hs, hgood⟩ := Budget.indices_of_exclusions a b n E
  obtain ⟨p, j, hp, hj, wp, hJj⟩ := Budget.Tail.witness_outside h hb hn hJ s (by omega)
  have hs' : (insert j (insert (n - j) s)).card ≤ n.sqrt := by
    have := card_insert_le (n - j) s
    have := card_insert_le j (insert (n - j) s)
    omega
  obtain ⟨q, k, hq, hk, wq, hJk⟩ := Budget.Tail.witness_outside h hb hn hJ _ hs'
  simp only [mem_insert, not_or] at hk
  have := wp.le
  exact weighted_irreducible F wp wq (by omega) (by omega) hF hu
    (hw _ _ hp (hgood _ _ wp hj) hJj wp) (hw _ _ hq (hgood _ _ wq hk.2.2) hJk wq)

/-- The finite-degree group theorem requires good weights only at
witness indices past the specified prefix. -/
theorem group_of_card_after_tail (F : Type*) [Field F] [NumberField F]
    (h : a.natAbs.Coprime b) (hb : 2 ≤ b) (hn : bound a b c ≤ n)
    (hF : UnramifiedAbove F n) (hu : ∀ i ≤ n, u i ≠ 0)
    (hJ : 100 * J ≤ n) (hc : E.card + 2 ≤ n.sqrt)
    (hw : ∀ p j, n + c < p → p ∉ E → J ≤ j →
      Witness a b n p j → GoodWeights n p j u) :
    let g := (row a b n u).map (Rat.castHom F)
    Irreducible g ∧ Central.alt g ≤ Central.image g ∧ (Odd n → Central.image g = ⊤) := by
  have hi := irreducible_of_card_after_tail F h hb hn hF hu hJ hc hw
  have ht := tests_of_card_after_tail h hb hn hJ hc
  have hd : ((row a b n u).map (Rat.castHom F)).natDegree = n := by
    obtain ⟨j, _, _, _, p, w, _⟩ := ht.short
    rw [natDegree_map, w.degree hu]
  refine ⟨hi, Inertia.Types.large_image ?_ hi hd (by unfold bound at hn; omega)⟩
  apply ht.mono
  rintro j ⟨p, w, hp, hout, hJj⟩
  have : Fact p.Prime := ⟨w.prime⟩
  simpa only [w.degree hu] using
    Inertia.twoEdge_cycles (w.twoEdge_weights hu (hw _ _ hp hout hJj w))
      (by rw [w.degree hu]; exact w.large) (hF p w.prime w.large) rfl

end TaylorGalois.Reciprocal
