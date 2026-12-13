import TaylorGalois.EffectiveLabels
import TaylorGalois.EffectiveProgramLabels

/-!
# Limit-computable reals and computable densities

Rational inputs are explicitly coded by three natural numbers: `(a,b,d)`
represents `(a-b)/(d+1)`.  This redundant encoding covers all rationals and
avoids assuming a computability instance for rational field operations.
All arithmetic used by the rounded-sum construction is proved computable
on these codes.
-/

namespace TaylorGalois.Frequency.Programs

open Filter Topology Finset

/-- A natural-number representation of an arbitrary signed rational. -/
abbrev RationalCode := (ℕ × ℕ) × ℕ

def rationalValue (c : RationalCode) : ℚ :=
  ((c.1.1 : ℚ) - c.1.2) / (c.2 + 1)

/-- A real is limit-computable when it is a limit of a computable sequence
of rational codes.  No computable convergence rate is required. -/
def LimitComputable (t : ℝ) : Prop :=
  ∃ q : ℕ → RationalCode, Computable q ∧
    Tendsto (fun n => (rationalValue (q n) : ℝ)) atTop (𝓝 t)

def clippedPair (c : RationalCode) : ℕ × ℕ :=
  (min (c.1.1 - c.1.2) (c.2 + 1), c.2 + 1)

def pairValue (c : ℕ × ℕ) : ℚ := (c.1 : ℚ) / c.2

theorem clippedPair_primrec : Primrec clippedPair :=
  (Primrec.nat_min.comp
    (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec.succ.comp Primrec.snd)).pair (Primrec.succ.comp Primrec.snd)

theorem clippedPair_pos (c : RationalCode) : 0 < (clippedPair c).2 := Nat.succ_pos _

theorem clippedPair_value (c : RationalCode) :
    pairValue (clippedPair c) = clip (rationalValue c) := by
  rcases c with ⟨⟨a,b⟩,d⟩
  have hd : 0 < (d : ℚ) + 1 := by positivity
  by_cases hba : b ≤ a
  · have hab : 0 ≤ (a : ℚ) - b := sub_nonneg.mpr (by exact_mod_cast hba)
    simp only [clippedPair, pairValue, rationalValue, clip, Nat.cast_min,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub hba]
    rw [← min_div_div_right hd.le, div_self hd.ne']
    rw [max_eq_right (le_min zero_le_one (div_nonneg hab hd.le)), min_comm]
  · have hab : (a : ℚ) - b ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hba))
    have hq : ((a : ℚ) - b) / ((d : ℚ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hab hd.le
    simp only [clippedPair, pairValue, rationalValue, clip,
      Nat.sub_eq_zero_of_le (le_of_not_ge hba), Nat.zero_min, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, zero_div]
    rw [min_eq_right (hq.trans zero_le_one), max_eq_left hq]

def addPairs (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.2 + y.1 * x.2, x.2 * y.2)

theorem addPairs_primrec : Primrec₂ addPairs :=
  (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem pairValue_addPairs (x y : ℕ × ℕ) (hx : 0 < x.2) (hy : 0 < y.2) :
    pairValue (addPairs x y) = pairValue x + pairValue y := by
  have hx' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [pairValue, addPairs, Nat.cast_add, Nat.cast_mul]
  field_simp

/-- Exact cumulative sums, keeping an unreduced positive denominator. -/
def sumCode (q : ℕ → RationalCode) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (0,1) (fun j s => addPairs s (clippedPair (q j))) n

theorem sumCode_computable {q : ℕ → RationalCode} (hq : Computable q) :
    Computable (sumCode q) := by
  have hs : Computable (fun z : ℕ × (ℕ × ℕ) => addPairs z.2 (clippedPair (q z.1))) :=
    addPairs_primrec.to_comp.comp Computable.snd
      (clippedPair_primrec.to_comp.comp (hq.comp Computable.fst))
  exact Computable.nat_rec Computable.id (Computable.const (0,1))
    (hs.comp Computable.snd).to₂

theorem sumCode_pos (q : ℕ → RationalCode) (n : ℕ) : 0 < (sumCode q n).2 := by
  induction n with
  | zero => simp [sumCode]
  | succ n ih => exact Nat.mul_pos ih (clippedPair_pos _)

theorem sumCode_value (q : ℕ → RationalCode) (n : ℕ) :
    pairValue (sumCode q n) = ∑ j ∈ range n, clip (rationalValue (q j)) := by
  induction n with
  | zero => simp [sumCode, pairValue]
  | succ n ih =>
    change pairValue (addPairs (sumCode q n) (clippedPair (q n))) = _
    rw [pairValue_addPairs _ _ (sumCode_pos q n) (clippedPair_pos _),
      ih, clippedPair_value, sum_range_succ]

def jumpsCode (q : ℕ → RationalCode) (n : ℕ) : Bool :=
  decide ((sumCode q (n-1)).1 / (sumCode q (n-1)).2 <
    (sumCode q n).1 / (sumCode q n).2)

theorem jumpsCode_computable {q : ℕ → RationalCode} (hq : Computable q) :
    Computable (jumpsCode q) := by
  have hsum := sumCode_computable hq
  have hfloor : Computable (fun n => (sumCode q n).1 / (sumCode q n).2) :=
    Primrec.nat_div.to_comp.comp (Computable.fst.comp hsum) (Computable.snd.comp hsum)
  exact Primrec.nat_lt.decide.to_comp.comp
    (hfloor.comp (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1))) hfloor

theorem jumpsCode_eq (q : ℕ → RationalCode) :
    jumpsCode q = singleLabels (fun n => rationalValue (q n)) := by
  funext n
  simp only [jumpsCode, singleLabels, jumps, Function.comp_apply]
  rw [← sumCode_value, ← sumCode_value]
  simp only [pairValue, Nat.floor_div_eq_div]

/-- A computable rational approximation produces a computable Boolean
stream with exactly the prescribed limiting density. -/
theorem LimitComputable.exists_density {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : LimitComputable t) :
    ∃ x : ℕ → Bool, Computable x ∧ Tendsto (freq (labels x)) atTop (𝓝 t) := by
  obtain ⟨q, hq, hlim⟩ := h
  refine ⟨jumpsCode q, jumpsCode_computable hq, ?_⟩
  rw [jumpsCode_eq]
  exact singleLabels_limit ht hlim

/-- Count the true labels in degrees one through `n`, omitting degrees
one and two according to the manuscript's convention. -/
def labelCount (x : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun j c => c + if decide (3 ≤ j+1) && x (j+1) then 1 else 0) n

theorem labelCount_computable {x : ℕ → Bool} (hx : Computable x) :
    Computable (labelCount x) := by
  have hb : Computable (fun j => if decide (3 ≤ j+1) && x (j+1) then (1 : ℕ) else 0) := by
    exact (Computable.cond
      (Primrec.and.to_comp.comp
        (Primrec.nat_le.decide.to_comp.comp (Computable.const 3) Primrec.succ.to_comp)
        (hx.comp Primrec.succ.to_comp))
      (Computable.const 1) (Computable.const 0)).of_eq fun _ => by
        simp [Bool.cond_eq_ite]
  have hs : Computable (fun z : ℕ × ℕ =>
      z.2 + if decide (3 ≤ z.1+1) && x (z.1+1) then (1 : ℕ) else 0) :=
    Primrec.nat_add.to_comp.comp Computable.snd (hb.comp Computable.fst)
  exact Computable.nat_rec Computable.id (Computable.const 0) (hs.comp Computable.snd).to₂

theorem labelCount_eq_sum (x : ℕ → Bool) (n : ℕ) :
    (labelCount x n : ℝ) = ∑ j ∈ range n, digit (labels x) j := by
  induction n with
  | zero => simp [labelCount]
  | succ n ih =>
    change ((labelCount x n + if decide (3 ≤ n+1) && x (n+1) then 1 else 0 : ℕ) : ℝ) = _
    rw [Nat.cast_add, sum_range_succ, ih]
    by_cases hn : 3 ≤ n+1 <;> cases hx : x (n+1) <;> simp [digit, labels, hn, hx]

theorem freq_eq_labelCount (x : ℕ → Bool) (n : ℕ) :
    freq (labels x) n = (labelCount x n : ℝ) / n := by
  have hsubset : labels x ⊆ Set.Ici 3 := fun _ h => h.1
  rw [freq, Set.inter_eq_self_of_subset_left hsubset, mean, ← labelCount_eq_sum,
    div_eq_inv_mul]

/-- A density of a computable Boolean stream is limit-computable: its
actual finite-prefix counts give the rational approximations. -/
theorem density_limitComputable {x : ℕ → Bool} (hx : Computable x) {t : ℝ}
    (h : Tendsto (freq (labels x)) atTop (𝓝 t)) : LimitComputable t := by
  refine ⟨fun n => ((labelCount x (n+1), 0), n),
    (((labelCount_computable hx).comp Primrec.succ.to_comp).pair
      (Computable.const 0)).pair Computable.id, ?_⟩
  apply (h.comp (tendsto_add_atTop_nat 1)).congr'
  exact Filter.Eventually.of_forall fun n => by
    simp [rationalValue, freq_eq_labelCount, Rat.cast_div]

/-- Exact characterization of attainable computable Boolean densities
on the whole unit interval, with genuine `Computable` hypotheses. -/
theorem limitComputable_iff_density {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LimitComputable t ↔
      ∃ x : ℕ → Bool, Computable x ∧ Tendsto (freq (labels x)) atTop (𝓝 t) :=
  ⟨fun h => h.exists_density ht,
    fun ⟨_, hx, hlim⟩ => density_limitComputable hx hlim⟩

/-- The density characterization with the standard machine numbering,
including the exact evaluation equation for every input. -/
theorem limitComputable_iff_numbered_density {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    LimitComputable t ↔ ∃ c : Nat.Partrec.Code, ∃ x : ℕ → Bool,
      Computes c x ∧ Tendsto (freq (labels x)) atTop (𝓝 t) := by
  rw [limitComputable_iff_density ht]
  constructor
  · rintro ⟨x, hx, hlim⟩
    obtain ⟨c, hc⟩ := (computable_iff_computes x).mp hx
    exact ⟨c, x, hc, hlim⟩
  · rintro ⟨c, x, hc, hlim⟩
    exact ⟨x, (computable_iff_computes x).mpr ⟨c,hc⟩, hlim⟩

end TaylorGalois.Frequency.Programs
