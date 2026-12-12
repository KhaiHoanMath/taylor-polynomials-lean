import TaylorGalois.PrescribeStageTests
import TaylorGalois.PrescribeMoves
import TaylorGalois.PrescribeUpper

/-!
# Effective choice at one stage

A single search runs through candidates for the next coefficient,
the distinguished root (zero if none), and two finite certificates.
It does not have to decide when a proposed coefficient admits no
certificates. Existence of a successful packet follows from simultaneous
specialization and completeness of the two tests.
-/

namespace TaylorGalois.Prescription.Effective

open Polynomial Specialization TaylorGalois.Hutchinson.Morse

def updateAt (a : ℕ → ℚ) (n : ℕ) (t : ℚ) (i : ℕ) : ℚ :=
  if i = n+1 then t else a i

variable {a : ℕ → ℚ} {n : ℕ} {t η : ℚ} {B : ℕ → Bool}

theorem updateAt_agree (i : ℕ) (hi : i < n+1) : updateAt a n t i = a i := by
  simp [updateAt,hi.ne]

@[simp] theorem updateAt_eq : updateAt a n t (n+1) = t := by simp [updateAt]

theorem updateAt_pos (ha : ∀ i < n+1, 0 < a i) (ht : 0 < t) :
    ∀ i ≤ n+1, 0 < updateAt a n t i := by
  intro i hi
  rcases hi.eq_or_lt with rfl|h
  · rwa [updateAt_eq]
  · rw [updateAt_agree _ h]
    exact ha i h

abbrev indices (B : ℕ → Bool) := {n | B n = true}

instance (B : ℕ → Bool) (n : ℕ) : Decidable (exceptionalIndex (indices B) n) :=
  inferInstanceAs (Decidable (3 ≤ n ∧ ¬ B n = true))

abbrev Packet (a : ℕ → ℚ) (n : ℕ) :=
  Σ t : ℚ, ℕ × StagePacket (n+1) × SwapPacket (updateAt a n t) n

def good (B : ℕ → Bool) (a : ℕ → ℚ) (n : ℕ) (η : ℚ) (p : Packet a n) : Prop :=
  0 < p.1 ∧ p.1 < η ∧
  (¬ exceptionalIndex (indices B) (n+1) → p.2.1 = 0) ∧
  (exceptionalIndex (indices B) (n+1) → 0 < p.2.1 ∧
    (segmentCode (updateAt a n p.1) 0 (n+1)).eval (-(p.2.1:ℚ)) = 0) ∧
  validStage (updateAt a n p.1) (n+1) p.2.2.1 ∧
  validSwaps (updateAt a n p.1) n p.2.1 p.2.2.2

instance (B : ℕ → Bool) (a : ℕ → ℚ) (n : ℕ) (η : ℚ) (p : Packet a n) :
    Decidable (good B a n η p) := by
  unfold good
  infer_instance

structure StepResult (B : ℕ → Bool) (a : ℕ → ℚ) (n : ℕ) (η : ℚ) (p : ℚ × ℕ) : Prop where
  pos : 0 < p.1
  small : p.1 < η
  stage : Stage (n+1) (updateAt a n p.1)
  free : ¬ exceptionalIndex (indices B) (n+1) → p.2 = 0
  pointed : exceptionalIndex (indices B) (n+1) → 0 < p.2 ∧
    (trunc (updateAt a n p.1) (n+1)).IsRoot (-(p.2:ℚ))
  swaps : SwapsAt (updateAt a n p.1) n p.2

theorem good_sound (ha : ∀ i < n+1, 0 < a i) (p : Packet a n)
    (h : good B a n η p) : StepResult B a n η (p.1,p.2.1) := by
  obtain ⟨ht,ht',hf,hp,hstage,hswap⟩ := h
  have hb := updateAt_pos ha ht
  refine ⟨ht,ht',validStage_sound hb _ hstage,hf,?_,validSwaps_sound hb _ hswap⟩
  simpa only [segmentCode_eq,trunc,Polynomial.IsRoot] using hp

theorem good_exists (B : ℕ → Bool) (hn : 1 ≤ n) (ha : ∀ i < n+1, 0 < a i)
    (hs : Stage n a) (hη : 0 < η) : ∃ p, good B a n η p := by
  obtain ⟨t,ht,hsmall,ht'⟩ := stage_step (swapping_step (indices B)) (n+1)
    (by omega) a ha η (by exact_mod_cast hη)
  obtain ⟨hw,hstage⟩ := ht' (updateAt a n t) updateAt_agree updateAt_eq
  obtain ⟨u,hf,hp,hswap⟩ := hw n rfl ((stage_agree updateAt_agree).mpr hs)
  have hb := updateAt_pos ha ht
  obtain ⟨c,hc⟩ := validStage_complete hb hstage
  obtain ⟨w,hw⟩ := validSwaps_complete hb hswap
  refine ⟨⟨t,u,c,w⟩,ht,Rat.cast_lt.mp hsmall,hf,?_,hc,hw⟩
  simpa only [segmentCode_eq,trunc,Polynomial.IsRoot] using hp

/-- Enumerate all packets and return the numerical part of the first success. -/
def select (B : ℕ → Bool) (a : ℕ → ℚ) (n : ℕ) (η : ℚ) (hn : 1 ≤ n)
    (ha : ∀ i < n+1, 0 < a i) (hs : Stage n a) (hη : 0 < η) :
    {p // StepResult B a n η p} :=
  let c := search (good B a n η) (good_exists B hn ha hs hη)
  ⟨(c.val.1,c.val.2.1),good_sound ha c.val c.property⟩

end TaylorGalois.Prescription.Effective
