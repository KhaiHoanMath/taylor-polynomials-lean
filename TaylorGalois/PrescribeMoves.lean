import TaylorGalois.PrescribeRowTests

/-! # Soundness and completeness of the transposition certificates -/

namespace TaylorGalois.Prescription.Effective
open Polynomial Finset Specialization Equiv

variable {a : ℕ → ℚ} {n u : ℕ} {M : ℚ[X]} {α : Qbar}

theorem Model.move_iff (h : Model M α) (ha : ∀ i ≤ n+1, 0 < a i)
    (e : Values a n ℚ[X]) (he : ∀ i, listingTest M (rowCode a n i) (e i))
    (i : Fin n) (x y b : ℚ[X]) (φ : AutQ) (hb : aeval α b = φ α) :
    moveTest e u M i x y b ↔ ∀ j z, active a n u j z →
      φ z = if j = some i then swap (aeval α x) (aeval α y) z else z := by
  have hr := h.root.map φ
  rw [moveTest,h.root_iff,hb,and_iff_right hr]
  have hf (j) (l : Slot a n j) :
      same M (compose (e j l) b) (if j = some i then swapCode M x y (e j l) else e j l) ↔
      φ (aeval α (e j l)) = if j = some i then
        swap (aeval α x) (aeval α y) (aeval α (e j l)) else aeval α (e j l) := by
    rw [h.same_iff,conjugate_eval hb]
    split <;> simp only [h.swapCode_eq]
  constructor
  · intro ht j z hz
    obtain ⟨l,hl,rfl⟩ := (h.active_iff ha e he j z).mp hz
    exact (hf j l).mp (ht j l hl)
  · intro ht j l hl
    exact (hf j l).mpr (ht j _ ((h.active_iff ha e he j _).mpr ⟨l,hl,rfl⟩))

abbrev SwapPacket (a : ℕ → ℚ) (n : ℕ) := ℤ[X] × Values a n ℚ[X] × Moves a n

def validSwaps (a : ℕ → ℚ) (n u : ℕ) (c : SwapPacket a n) :=
  irreducibleTest c.1 = true ∧
  (∀ i, listingTest (liftInt c.1) (rowCode a n i) (c.2.1 i)) ∧
  allMoves c.2.1 u (liftInt c.1) c.2.2

instance (a : ℕ → ℚ) (n u : ℕ) (c : SwapPacket a n) : Decidable (validSwaps a n u c) := by
  unfold validSwaps
  infer_instance

theorem validSwaps_sound (ha : ∀ i ≤ n+1, 0 < a i) (c : SwapPacket a n)
    (hc : validSwaps a n u c) : SwapsAt a n u := by
  rcases c with ⟨P,e,w⟩
  obtain ⟨hp,he,hw⟩ := hc
  obtain ⟨α,h⟩ := model_of_pass hp
  intro i x y hx hy
  obtain ⟨j,hj,rfl⟩ := (h.active_iff ha e he _ _).mp hx
  obtain ⟨k,hk,rfl⟩ := (h.active_iff ha e he _ _).mp hy
  have ht := hw i j k hj hk
  obtain ⟨φ,hφ⟩ := h.lift _ ((h.root_iff _ _).mp ht.1)
  exact ⟨φ,(h.move_iff ha e he i _ _ _ φ hφ.symm).mp ht⟩

theorem validSwaps_complete (ha : ∀ i ≤ n+1, 0 < a i) (hs : SwapsAt a n u) :
    ∃ c, validSwaps a n u c := by
  choose x hx using fun i => exists_listing (rowCode a n i)
  obtain ⟨P,α,e,hp,h,hx',hg⟩ := model_exists_family x
  have he (i : Option (Fin n)) : listingTest (liftInt P) (rowCode a n i) (e i) := by
    rw [h.listingTest_iff]
    simpa only [hx'] using hx i
  have get (i : Fin n) (j k : Slot a n (some i)) :
      ∃ b, allowedCode u (some i) (liftInt P) (e (some i) j) →
        allowedCode u (some i) (liftInt P) (e (some i) k) →
        moveTest e u (liftInt P) i (e (some i) j) (e (some i) k) b := by
    by_cases hj : allowedCode u (some i) (liftInt P) (e (some i) j)
    · by_cases hk : allowedCode u (some i) (liftInt P) (e (some i) k)
      · have he' := h.active_iff (u := u) ha e he (some i)
        obtain ⟨φ,hφ⟩ := hs i _ _ ((he' _).mpr ⟨j,hj,rfl⟩) ((he' _).mpr ⟨k,hk,rfl⟩)
        obtain ⟨b,hb⟩ := hg φ
        exact ⟨b,fun _ _ => (h.move_iff ha e he i _ _ b φ hb).mpr hφ⟩
      exact ⟨0,fun _ h => (hk h).elim⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose w hw using get
  exact ⟨⟨P,e,w⟩,hp,he,hw⟩

end TaylorGalois.Prescription.Effective
