import TaylorGalois.SieveRare
import TaylorGalois.SieveBiasSmall
import TaylorGalois.SieveRobustCube

/-!
# Square-root bound with exceptional primes varying from row to row

The small square classes are counted by deleting the union of a
bounded number of exceptional sets. The other classes may be much
more numerous, so we use the mean of each character over the primes
in the cubic amplification.
-/

namespace TaylorGalois.Sieve
open Finset Filter Reciprocal
open scoped Classical

variable {P S : Finset ℕ} {n A B K C : ℕ} {d : ℕ → ℤ} {t : ℕ → ℕ}

private theorem robust_count {H : ℕ} (hH : 4 ≤ H) (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hcube : 12288*(A*n)^2 ≤ P.card^3)
    (hsmall : ∀ D : Finset ℤ, (∀ z ∈ D, Squarefree z ∧ z.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ z ∈ D, Mostly P H z) → D.card ≤ C)
    (hsf : ∀ m ∈ S, Squarefree (d m)) (ht : ∀ m ∈ S, 0 < t m)
    (hsize : ∀ m ∈ S, (d m).natAbs * (t m)^2 ≤ A*n)
    (htest : ∀ m ∈ S, Mostly P H (d m))
    (hcard : ∀ U ⊆ S, ∀ R : ℕ, (∀ m ∈ U, t m ≤ R) → U.card ≤ (U.image d).card * (2*R)) :
    S.card ≤ (C + 768*((B+1)*K)^3) * (4*(A+1)*n.sqrt) := by
  let L := Nat.log 2 n+1
  let small (m : ℕ) := (d m).natAbs ≤ L^6
  let U := S.filter small
  let V := S.filter fun m => ¬small m
  have hu : U ⊆ S := filter_subset _ _
  have hv : V ⊆ S := filter_subset _ _
  have hd : (U.image d).card ≤ C := by
    apply hsmall
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      exact ⟨hsf _ (hu hm), (mem_filter.mp hm).2⟩
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      exact htest _ (hu hm)
  have h₁ : U.card ≤ C * (4*(A+1)*n.sqrt) := by
    rw [← mul_one U.card]
    exact (scaled_class_count hn (by decide : 0 < 1) (fun m hm => hsize m (hu hm))
      (fun m hm => Int.natAbs_pos.mpr (hsf m (hu hm)).ne_zero) (hcard U hu)).trans
      (Nat.mul_le_mul_right _ hd)
  have hd' : (V.image d).card ≤ 768*((B+1)*K*L)^3 := by
    apply robust_class_bound hn hp _ _ hk hcube
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      exact ⟨hsf m (hv hm), (Nat.le_mul_of_pos_right _ (pow_pos (ht m (hv hm)) 2)).trans
        (hsize m (hv hm))⟩
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      exact (htest _ (hv hm)).bias hH
  have h₂ : V.card ≤ 768*((B+1)*K)^3 * (4*(A+1)*n.sqrt) := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < L from Nat.succ_pos _) 3)
    calc
      _ ≤ (V.image d).card * (4*(A+1)*n.sqrt) := by
        apply scaled_class_count hn (by unfold L; positivity)
          (fun m hm => hsize m (hv hm)) _ (hcard V hv)
        intro m hm
        rw [← pow_mul]
        exact le_of_not_ge (mem_filter.mp hm).2
      _ ≤ 768*((B+1)*K*L)^3 * (4*(A+1)*n.sqrt) := Nat.mul_le_mul_right _ hd'
      _ = _ := by rw [mul_pow, ← mul_assoc 768, mul_right_comm (768*_)]
  have he : U.card + V.card = S.card := card_filter_add_card_filter_not small
  rw [← he,add_mul]
  exact Nat.add_le_add h₁ h₂

variable {T : Finset ℤ} {a δ : ℤ} {b : ℕ}

def Survives (a δ : ℤ) (b H : ℕ) (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
    δ * discSign m * a * (a + b * (m:ℤ)) = d * (t:ℤ)^2 ∧ Mostly P H d


private theorem robust_windows_core (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (B K H C : ℕ) (hH : 4 ≤ H)
    (small : ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) → n ≤ K*(Nat.log 2 n+1)*P.card →
      ∀ D : Finset ℤ, (∀ z ∈ D, Squarefree z ∧ z.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ z ∈ D, Mostly P H z) → D.card ≤ C) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) → n ≤ K*(Nat.log 2 n+1)*P.card →
      ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ 2*n) →
      (∀ m ∈ S, ∃ δ ∈ T, Survives a δ b H P m) → S.card ≤ c*n.sqrt := by
  let A := height T a b
  let c := (C + 768*((B+1)*K)^3) * (4*(A+1))
  refine ⟨T.card*c,?_⟩
  filter_upwards [small, eventually_cube (8*A) K,
    eventually_gt_atTop 0] with n hw hg hn
  intro P hp hk S hS hloc
  have hc : 12288*(A*n)^2 ≤ P.card^3 :=
    (show 12288*(A*n)^2 = 192*(8*A*n)^2 by ring).trans_le (hg P.card hk)
  let R (δ : ℤ) := S.filter (Survives a δ b H P)
  have hu : S ⊆ T.biUnion R := by
    intro m hm
    obtain ⟨δ,hδ,hδ'⟩ := hloc m hm
    exact mem_biUnion.mpr ⟨δ,hδ,mem_filter.mpr ⟨hm,hδ'⟩⟩
  have hbound (δ : ℤ) (hδ : δ ∈ T) : (R δ).card ≤ c*n.sqrt := by
    have hg' (m : ℕ) (hm : m ∈ R δ) : Survives a δ b H P m := (mem_filter.mp hm).2
    unfold Survives at hg'
    choose! d t hsf ht he htest using hg'
    unfold c
    rw [mul_assoc]
    refine robust_count hH hn (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) hk hc (hw P hp hk)
      hsf ht ?_ htest ?_
    · intro m hm
      have h := numerator_le hδ hn (hS m (mem_filter.mp hm).1) (a := a) (b := b)
      rwa [he m hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
    · exact fun _ hu' _ hr => card_of_bounded_roots (hT δ hδ) ha hb
        (fun m hm => ht m (hu' hm)) hr (fun m hm => he m (hu' hm))
  calc
    _ ≤ ∑ δ ∈ T, (R δ).card := (card_le_card hu).trans card_biUnion_le
    _ ≤ ∑ _ ∈ T, c*n.sqrt := sum_le_sum hbound
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

theorem robust_windows (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (B K : ℕ) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) → n ≤ K*(Nat.log 2 n+1)*P.card →
      ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ 2*n) →
      (∀ m ∈ S, ∃ δ ∈ T, Survives a δ b (allowance B K) P m) → S.card ≤ c*n.sqrt := by
  exact robust_windows_core hT ha hb B K _ _ (by unfold allowance; omega) (small_classes_mostly B K)

theorem robust_quarter (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (B K : ℕ) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) → n ≤ K*(Nat.log 2 n+1)*P.card →
      ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ 2*n) →
      (∀ m ∈ S, ∃ δ ∈ T, Survives a δ b 4 P m) → S.card ≤ c*n.sqrt := by
  obtain ⟨C,hC⟩ := small_classes_bias B K
  refine robust_windows_core hT ha hb B K 4 C le_rfl ?_
  filter_upwards [hC] with n hn P hp hk D hD hm
  exact hn P hp hk D hD (fun d hd => (hm d hd).bias le_rfl)

end TaylorGalois.Sieve
