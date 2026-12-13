import TaylorGalois.AlphabetMain
import TaylorGalois.RandomBonferroni
import TaylorGalois.RandomPolynomialMixing
import Mathlib.MeasureTheory.Measure.Real

/-!
# The finite coefficient model and the infinite iid word measure

Every event depending on a finite initial coefficient vector has exactly
the finite weighted mass used by the Fourier and sieve modules. Reversing
that vector preserves its law and matches the monic reversal of a Taylor
section. This identifies the probability spaces without an independence
assumption beyond the already defined product measure.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 500000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset MeasureTheory
open scoped BigOperators Classical ENNReal

variable {L : ℕ} [NeZero L]

def wordPrefix (n : ℕ) (w : Alphabet.Word L) : Fin n → Fin L := fun i => w i.val

omit [NeZero L] in
theorem wordPrefix_measurable (n : ℕ) : Measurable (wordPrefix (L := L) n) := by
  unfold wordPrefix
  fun_prop

theorem iid_prefix_fiber {p : Fin L → ℝ} (hp : ∀ j, 0 < p j)
    (hs : ∑ j, p j = 1) (n : ℕ) (a : Fin n → Fin L) :
    Alphabet.iid p {w | wordPrefix n w = a} =
      ENNReal.ofReal (vectorMass (fun _ : Fin n => p) a) := by
  let := Alphabet.distribution_prob hp hs
  let a' : ℕ → Fin L := fun j => if hj : j < n then a ⟨j,hj⟩ else 0
  have he : {w : Alphabet.Word L | wordPrefix n w = a} =
      (range n : Set ℕ).pi (fun j => {a' j}) := by
    ext w
    simp only [Set.mem_ofPred_eq,Set.mem_pi,mem_coe,mem_range,Set.mem_singleton_iff]
    constructor
    · intro h j hj
      have hh := congrFun h ⟨j,hj⟩
      simpa only [wordPrefix,a',dif_pos hj] using hh
    · intro h
      funext i
      simpa only [wordPrefix,a',dif_pos i.isLt] using h i.val i.isLt
  rw [he,Alphabet.iid,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp_rw [Alphabet.distribution_singleton]
  rw [vectorMass,ENNReal.ofReal_prod_of_nonneg (fun i _ => (hp (a i)).le)]
  have hh := Fin.prod_univ_eq_prod_range (fun j => ENNReal.ofReal (p (a' j))) n
  calc
    _ = ∏ i : Fin n, ENNReal.ofReal (p (a' i.val)) := hh.symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      simp only [a',dif_pos i.isLt]

/-- Exact identification for every predicate on a finite coefficient vector. -/
theorem iid_prefix_event {p : Fin L → ℝ} (hp : ∀ j, 0 < p j)
    (hs : ∑ j, p j = 1) (n : ℕ) (E : (Fin n → Fin L) → Prop) :
    (Alphabet.iid p {w | E (wordPrefix n w)}).toReal =
      eventMass (vectorMass (fun _ : Fin n => p)) E := by
  let s : Finset (Fin n → Fin L) := univ.filter E
  have hm (a : Fin n → Fin L) : MeasurableSet ((wordPrefix (L := L) n) ⁻¹' {a}) :=
    (wordPrefix_measurable n) (measurableSet_singleton a)
  have hf (a : Fin n → Fin L) :
      (Alphabet.iid p ((wordPrefix (L := L) n) ⁻¹' {a})).toReal =
        vectorMass (fun _ : Fin n => p) a := by
    rw [show (wordPrefix (L := L) n) ⁻¹' {a} = {w | wordPrefix n w = a} from rfl,
      iid_prefix_fiber hp hs n a,ENNReal.toReal_ofReal
        (vectorMass_nonneg (fun _ j => (hp j).le) a)]
  have hh := sum_measureReal_preimage_singleton (μ := Alphabet.iid p) s
    (fun a _ => hm a) (fun a _ => by
      change Alphabet.iid p {w | wordPrefix n w = a} ≠ ⊤
      rw [iid_prefix_fiber hp hs n a]
      exact ENNReal.ofReal_ne_top)
  have he : (wordPrefix (L := L) n) ⁻¹' (s : Set (Fin n → Fin L)) =
      {w | E (wordPrefix n w)} := by ext w; simp [s]
  rw [he] at hh
  change (Alphabet.iid p).real {w | E (wordPrefix n w)} = _
  rw [← hh]
  simp_rw [measureReal_def,hf]
  dsimp only [s]
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : E a
  · simp only [if_pos ha]
  · simp only [if_neg ha]

def reverseVector (n : ℕ) : (Fin n → Fin L) ≃ (Fin n → Fin L) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

omit [NeZero L] in
@[simp] theorem reverseVector_apply (n : ℕ) (a : Fin n → Fin L) (i : Fin n) :
    reverseVector n a i = a i.rev := rfl

omit [NeZero L] in
theorem vectorMass_reverse (p : Fin L → ℝ) (n : ℕ) (a : Fin n → Fin L) :
    vectorMass (fun _ : Fin n => p) (reverseVector n a) =
      vectorMass (fun _ : Fin n => p) a := by
  change (∏ i : Fin n, p (a i.rev)) = ∏ i : Fin n, p (a i)
  exact Equiv.prod_comp (Fin.revPerm (n := n)) (fun i => p (a i))

omit [NeZero L] in
theorem eventMass_reverse (p : Fin L → ℝ) (n : ℕ) (E : (Fin n → Fin L) → Prop) :
    eventMass (vectorMass (fun _ : Fin n => p)) (fun a => E (reverseVector n a)) =
      eventMass (vectorMass (fun _ : Fin n => p)) E := by
  unfold eventMass
  apply Fintype.sum_equiv (reverseVector n)
  intro a
  rw [vectorMass_reverse]

theorem iid_reversed_prefix_event {p : Fin L → ℝ} (hp : ∀ j, 0 < p j)
    (hs : ∑ j, p j = 1) (n : ℕ) (E : (Fin n → Fin L) → Prop) :
    (Alphabet.iid p {w | E (reverseVector n (wordPrefix n w))}).toReal =
      eventMass (vectorMass (fun _ : Fin n => p)) E := by
  rw [iid_prefix_event hp hs n (fun a => E (reverseVector n a)),eventMass_reverse]

end TaylorGalois.RandomPolynomial
