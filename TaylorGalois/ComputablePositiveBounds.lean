import TaylorGalois.ComputableBoundedRun

/-!
# Computable positive minorants of effective real bounds

A certified dyadic approximation to a positive real number is searched
until the approximation exceeds twice its error radius. The radius is
then a positive rational strictly below the real number. This module
proves genuine computability on natural-number rational codes, uniformly
in the approximation program; real numbers appear only in correctness
and termination propositions.
-/

namespace TaylorGalois.Frequency.Programs.PositiveBounds
open CertificateSearch CertificateCode

/-- The exact rational error radius `2^(-k)`. -/
def radius (k : ℕ) : RationalCode :=
  RationalCode.inv (RationalCode.pow (RationalCode.ofNat 2) k)

@[fun_prop] theorem radius_primrec : Primrec radius := by unfold radius; fun_prop

@[simp] theorem value_radius (k : ℕ) : rationalValue (radius k) = ((2 : ℚ)^k)⁻¹ := by
  simp [radius]

/-- Certified real approximations are required only from degree two. -/
def Valid (q : ℕ → ℕ → RationalCode) : Prop :=
  ∃ ε : ℕ → ℝ,
    (∀ n, 2 ≤ n → ∀ k, |(rationalValue (q n k) : ℝ)-ε n| ≤ ((2:ℝ)^k)⁻¹) ∧
    (∀ n, 2 ≤ n → 0 < ε n)

def precisionTest (q : ℕ → ℕ → RationalCode) (n k : ℕ) : Bool :=
  decide (n<2) || strict (RationalCode.mul (RationalCode.ofNat 2) (radius k)) (q n k)

theorem precisionTest_iff (q : ℕ → ℕ → RationalCode) (n k : ℕ) :
    precisionTest q n k = true ↔ n<2 ∨ 2*((2:ℚ)^k)⁻¹ < rationalValue (q n k) := by
  simp only [precisionTest, Bool.or_eq_true, decide_eq_true_eq, strict_iff,
    RationalCode.value_mul, RationalCode.value_ofNat, value_radius, Nat.cast_ofNat]

theorem precision_exists (q : ℕ → ℕ → RationalCode) (h : Valid q) (n : ℕ) :
    ∃ k, precisionTest q n k = true := by
  by_cases hn : n<2
  · exact ⟨0,(precisionTest_iff q n 0).mpr (Or.inl hn)⟩
  obtain ⟨ε,hq,he⟩ := h
  have hn' : 2≤n := by omega
  have hpos := he n hn'
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0<ε n/3 by positivity)
    (show (2:ℝ)⁻¹<1 by norm_num)
  rw [inv_pow] at hk
  have hl := (abs_le.mp (hq n hn' k)).1
  refine ⟨k,(precisionTest_iff q n k).mpr (Or.inr ?_)⟩
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  linarith

def precision (q : ℕ → ℕ → RationalCode) (h : Valid q) (n : ℕ) : ℕ :=
  searchTotal (precisionTest q) (precision_exists q h) n

theorem precision_spec (q : ℕ → ℕ → RationalCode) (h : Valid q) (n : ℕ) :
    precisionTest q n (precision q h n) = true :=
  searchTotal_spec (precisionTest q) (precision_exists q h) n

def lowerCode (q : ℕ → ℕ → RationalCode) (h : Valid q) (n : ℕ) : RationalCode :=
  radius (precision q h n)

theorem lowerCode_pos (q : ℕ → ℕ → RationalCode) (h : Valid q) (n : ℕ) :
    0 < rationalValue (lowerCode q h n) := by
  rw [lowerCode,value_radius]
  positivity

theorem lowerCode_lt {ε : ℕ → ℝ} (q : ℕ → ℕ → RationalCode)
    (hq : ∀ n, 2≤n → ∀ k, |(rationalValue (q n k):ℝ)-ε n|≤((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2≤n → 0<ε n) (n : ℕ) (hn : 2≤n) :
    (rationalValue (lowerCode q ⟨ε,hq,he⟩ n):ℝ) < ε n := by
  let h : Valid q := ⟨ε,hq,he⟩
  let k := precision q h n
  have hs : 2*((2:ℚ)^k)⁻¹ < rationalValue (q n k) :=
    ((precisionTest_iff q n k).mp (precision_spec q h n)).resolve_left (by omega)
  have hs' := (Rat.cast_lt (K:=ℝ)).mpr hs
  have ha := (abs_le.mp (hq n hn k)).2
  change (rationalValue (radius k):ℝ) < ε n
  rw [value_radius]
  push_cast at hs' ⊢
  linarith

private theorem precisionCore_primrec : Primrec (fun p : (ℕ × ℕ) × RationalCode =>
    decide (p.1.1<2) || strict
      (RationalCode.mul (RationalCode.ofNat 2) (radius p.1.2)) p.2) := by fun_prop

theorem precisionTest_computable {α : Type*} [Primcodable α]
    {q : α → ℕ → ℕ → RationalCode}
    (hq : Computable (fun p : α × (ℕ × ℕ) => q p.1 p.2.1 p.2.2)) :
    Computable₂ (fun p : α × ℕ => precisionTest (q p.1) p.2) := by
  have hq' : Computable (fun p : (α × ℕ) × ℕ => q p.1.1 p.1.2 p.2) :=
    Computable.comp (f := fun p : α × (ℕ × ℕ) => q p.1 p.2.1 p.2.2)
      (g := fun p : (α × ℕ) × ℕ => (p.1.1,(p.1.2,p.2))) hq
      ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hi : Computable (fun p : (α × ℕ) × ℕ => ((p.1.2,p.2),q p.1.1 p.1.2 p.2)) :=
    ((Computable.snd.comp Computable.fst).pair Computable.snd).pair hq'
  exact Computable.comp
    (f := fun p : (ℕ × ℕ) × RationalCode => decide (p.1.1<2) ||
      strict (RationalCode.mul (RationalCode.ofNat 2) (radius p.1.2)) p.2)
    (g := fun p : (α × ℕ) × ℕ => ((p.1.2,p.2),q p.1.1 p.1.2 p.2))
    precisionCore_primrec.to_comp hi

theorem precision_computable {α : Type*} [Primcodable α]
    {q : α → ℕ → ℕ → RationalCode}
    (hq : Computable (fun p : α × (ℕ × ℕ) => q p.1 p.2.1 p.2.2))
    (h : ∀ a, Valid (q a)) :
    Computable₂ (fun a n => precision (q a) (h a) n) := by
  have hp := searchWith_partrec (precisionTest_computable hq)
  apply hp.of_eq
  intro p
  exact Part.eq_some_iff.mpr (Part.get_mem _)

theorem lowerCode_computable {α : Type*} [Primcodable α]
    {q : α → ℕ → ℕ → RationalCode}
    (hq : Computable (fun p : α × (ℕ × ℕ) => q p.1 p.2.1 p.2.2))
    (h : ∀ a, Valid (q a)) :
    Computable₂ (fun a n => lowerCode (q a) (h a) n) :=
  radius_primrec.to_comp.comp (precision_computable hq h)

/-- The real approximation data supply every positivity proof needed by
coefficient search, with a genuinely computable coded minorant. -/
def boundInput (q : ℕ → ℕ → RationalCode) (h : Valid q) :
    BoundedCertificateCode.BoundInput :=
  ⟨lowerCode q h,fun n _ => lowerCode_pos q h n⟩

end TaylorGalois.Frequency.Programs.PositiveBounds
