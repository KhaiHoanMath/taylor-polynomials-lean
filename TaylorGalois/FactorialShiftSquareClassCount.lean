import TaylorGalois.FactorialShiftSquareClassBound

/-!
# Many distinct square classes from many consecutive products

The map below chooses the squarefree representative of an actual
integer. Its fibers are controlled by the explicit uniform estimate,
giving a finite lower bound on the number of distinct representatives.
No conclusion about Dirichlet character sums is assumed or inferred.
-/

noncomputable section
namespace TaylorGalois.Mittag.SquareClassFibers
open Nat Finset
open scoped Classical

/-- A squarefree representative of the square class of a natural number. -/
def representative (N : ℕ) : ℕ := (Nat.sq_mul_squarefree N).choose

theorem representative_spec (N : ℕ) :
    ∃ b : ℕ,b^2*representative N=N ∧ Squarefree (representative N) :=
  (Nat.sq_mul_squarefree N).choose_spec

theorem representative_pos (N : ℕ) : 0 < representative N := by
  obtain ⟨b,_,h⟩ := representative_spec N
  exact Nat.pos_of_ne_zero h.ne_zero

theorem representative_le {N : ℕ} (hN : 0 < N) : representative N ≤ N := by
  obtain ⟨b,hb,_⟩ := representative_spec N
  exact Nat.le_of_dvd hN ⟨b^2,by
    calc N=b^2*representative N := hb.symm
         _=representative N*b^2 := Nat.mul_comm _ _⟩

theorem representative_mul_square (N : ℕ) : IsSquare (representative N*N) := by
  obtain ⟨b,hb,_⟩ := representative_spec N
  refine ⟨b*representative N,?_⟩
  calc
    _ = representative N*(b^2*representative N) :=
      congrArg (fun z => representative N*z) hb.symm
    _ = _ := by ring

/-- The squarefree representative of the consecutive product. -/
def productClass (s h n : ℕ) : ℕ := representative ((n+s+1).ascFactorial h)

theorem productClass_le {s h n X : ℕ} (hn : n ≤ X) :
    productClass s h n ≤ (X+s+h)^h := by
  apply (representative_le (Nat.ascFactorial_pos (n+s) h)).trans
  exact (Nat.ascFactorial_le_pow_add (n+s) h).trans
    (Nat.pow_le_pow_left (by omega) h)

/-- Uniform bound on each fiber in any subset of the initial interval. -/
theorem productClass_fiber_power (s h X D : ℕ) (S : Finset ℕ)
    (hh : 0 < h) (hS : S ⊆ Icc 0 X) (hD : D ∈ S.image (productClass s h)) :
    ((S.filter (fun n => productClass s h n=D)).card)^(4*h) ≤
      2^((4*h)*2^(4*h))*h.factorial*(X+s+h)^(3*h) := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hD
  have hd := representative_pos ((n+s+1).ascFactorial h)
  have hdx := productClass_le (s:=s) (h:=h) ((mem_Icc.mp (hS hn)).2)
  apply le_trans (Nat.pow_le_pow_left (card_le_card ?_) (4*h))
    (consecutive_square_class_count_fourth s h (productClass s h n) X hh hd hdx)
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hS hj,?_⟩
  rw [←he]
  exact representative_mul_square ((j+s+1).ascFactorial h)

/-- An exact integer-power lower bound on the number of distinct square
classes. It implies growth of order at least `X^(1/4)` for positive-density
sets; larger powers in `consecutive_square_class_count_power` improve it. -/
theorem distinct_productClasses_power (s h X : ℕ) (S : Finset ℕ)
    (hh : 0 < h) (hS : S ⊆ Icc 0 X) :
    S.card^(4*h) ≤ (S.image (productClass s h)).card^(4*h)*
      (2^((4*h)*2^(4*h))*h.factorial*(X+s+h)^(3*h)) := by
  by_cases hne : S.Nonempty
  · let T := S.image (productClass s h)
    let V := T.image (fun D => (S.filter (fun n => productClass s h n=D)).card)
    have hV : V.Nonempty := (hne.image _).image _
    let B := V.max' hV
    have hBp : B^(4*h) ≤ 2^((4*h)*2^(4*h))*h.factorial*(X+s+h)^(3*h) := by
      have hmem : B ∈ V := max'_mem _ hV
      obtain ⟨D,hD,he⟩ := mem_image.mp hmem
      rw [←he]
      exact productClass_fiber_power s h X D S hh hS hD
    have hcard : S.card ≤ T.card*B := by
      rw [card_eq_sum_card_image (productClass s h) S]
      calc
        _ ≤ ∑ D ∈ T,B := by
          apply sum_le_sum
          intro D hD
          exact le_max' V _ (mem_image.mpr ⟨D,hD,rfl⟩)
        _ = T.card*B := by simp
    calc
      _ ≤ (T.card*B)^(4*h) := Nat.pow_le_pow_left hcard _
      _ = T.card^(4*h)*B^(4*h) := by rw [mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hBp
  · have hzero : S=∅ := not_nonempty_iff_eq_empty.mp hne
    simp [hzero,show 4*h ≠ 0 by omega]

end TaylorGalois.Mittag.SquareClassFibers
