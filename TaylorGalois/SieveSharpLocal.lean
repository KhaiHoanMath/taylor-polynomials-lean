import TaylorGalois.CountFieldSieveLocal

/-!
# A uniform square-root bound from a bounded number of small classes

On a set of degrees in [n,2n], fix a discriminant twist. Write the
signed linear expression as d t², with d squarefree. The cubic
amplification permits O(log³ n) choices of d. For |d| above log⁶ n
the bound on t saves this entire factor. For the remaining d we
use a bound on the number of small classes only.
-/

namespace TaylorGalois.Sieve
open Finset Filter Reciprocal

/-- The small-class estimate needed by the uniform square-root argument. -/
def SmallClassBound (B K : ℕ) : Prop :=
  ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
    n ≤ K*(Nat.log 2 n+1)*P.card → ∀ D : Finset ℤ,
      (∀ d ∈ D, Squarefree d ∧ d.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ d ∈ D, ∀ p ∈ P, chi d p = 1) → D.card ≤ c

variable {S P : Finset ℕ} {n A B K L C : ℕ} {d : ℕ → ℤ} {t : ℕ → ℕ}

/-- Any lower bound L² for the sizes of the classes saves a factor L
in the root count. The estimate only uses integer arithmetic. -/
theorem scaled_class_count (hn : 0 < n) (hL : 0 < L)
    (hsize : ∀ m ∈ S, (d m).natAbs * (t m)^2 ≤ A*n)
    (hlower : ∀ m ∈ S, L^2 ≤ (d m).natAbs)
    (hcard : ∀ R : ℕ, (∀ m ∈ S, t m ≤ R) → S.card ≤ (S.image d).card * (2*R)) :
    S.card * L ≤ (S.image d).card * (4*(A+1)*n.sqrt) := by
  let R := (A+1)*2*n.sqrt
  have hub : A*n ≤ R^2 := by
    have hn' := Nat.sqrt_lt'.mp (Nat.lt_succ_self n.sqrt)
    have hs := Nat.sqrt_pos.mpr hn
    unfold R
    rw [mul_assoc, mul_pow]
    exact Nat.mul_le_mul (by nlinarith) (hn'.le.trans (Nat.pow_le_pow_left (by omega) 2))
  have ht (m : ℕ) (hm : m ∈ S) : t m ≤ R/L := by
    rw [Nat.le_div_iff_mul_le hL]
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    rw [mul_pow, mul_comm]
    exact (Nat.mul_le_mul_right _ (hlower m hm)).trans ((hsize m hm).trans hub)
  calc
    _ ≤ (S.image d).card * (2*(R/L))*L := Nat.mul_le_mul_right _ (hcard _ ht)
    _ = (S.image d).card * (2*((R/L)*L)) := by ring
    _ ≤ (S.image d).card * (2*R) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self R L))
    _ = _ := by unfold R; ring

/-- Amplification plus the weighted estimate for the tail. The extra
factor J allows one to keep a saving on any larger cutoff. -/
theorem large_class_count (hn : 0 < n) {J : ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hcube : 192*(A*n)^2 ≤ P.card^3)
    (hsf : ∀ m ∈ S, Squarefree (d m)) (ht : ∀ m ∈ S, 0 < t m)
    (hsize : ∀ m ∈ S, (d m).natAbs * (t m)^2 ≤ A*n)
    (hlower : ∀ m ∈ S, ((Nat.log 2 n+1)^3*J)^2 ≤ (d m).natAbs)
    (htest : ∀ m ∈ S, ∀ p ∈ P, chi (d m) p = 1)
    (hcard : ∀ R : ℕ, (∀ m ∈ S, t m ≤ R) → S.card ≤ (S.image d).card * (2*R)) :
    S.card * J ≤ 12*((B+1)*K)^3 * (4*(A+1)*n.sqrt) := by
  by_cases hJ : J = 0
  · simp [hJ]
  have hD : (S.image d).card ≤ 12*((B+1)*K*(Nat.log 2 n+1))^3 := by
    refine class_bound hn hp ?_ ?_ hk hcube
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      exact ⟨hsf m hm, (Nat.le_mul_of_pos_right _ (pow_pos (ht m hm) 2)).trans (hsize m hm)⟩
    · intro z hz
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hz
      exact htest _ hm
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < Nat.log 2 n+1) 3)
  calc
    _ = S.card * ((Nat.log 2 n+1)^3*J) := by ac_rfl
    _ ≤ (S.image d).card * (4*(A+1)*n.sqrt) :=
      scaled_class_count hn (by positivity) hsize hlower hcard
    _ ≤ 12*((B+1)*K*(Nat.log 2 n+1))^3 * (4*(A+1)*n.sqrt) := Nat.mul_le_mul_right _ hD
    _ = _ := by rw [mul_pow, ← mul_assoc 12, mul_right_comm (12*_)]

/-- The finite square-root estimate. The only input beyond the prime
supply and the elementary height/injectivity conditions is the bound
on the number of classes up to the sixth power of the logarithm. -/
theorem sharp_class_count_scaled {J : ℕ} (hJ : 0 < J) (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hcube : 192*(A*n)^2 ≤ P.card^3)
    (hsmall : ∀ D : Finset ℤ, (∀ z ∈ D, Squarefree z ∧ z.natAbs ≤ J^2 * (Nat.log 2 n+1)^6) →
      (∀ z ∈ D, ∀ p ∈ P, chi z p = 1) → D.card ≤ C)
    (hsf : ∀ m ∈ S, Squarefree (d m)) (ht : ∀ m ∈ S, 0 < t m)
    (hsize : ∀ m ∈ S, (d m).natAbs * (t m)^2 ≤ A*n)
    (hlower : ∀ m ∈ S, J^2 ≤ (d m).natAbs)
    (htest : ∀ m ∈ S, ∀ p ∈ P, chi (d m) p = 1)
    (hcard : ∀ U ⊆ S, ∀ R : ℕ, (∀ m ∈ U, t m ≤ R) → U.card ≤ (U.image d).card * (2*R)) :
    S.card * J ≤ (C + 12*((B+1)*K)^3) * (4*(A+1)*n.sqrt) := by
  let small (m : ℕ) := (d m).natAbs ≤ J^2 * (Nat.log 2 n+1)^6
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
  have h₁ : U.card * J ≤ (U.image d).card * (4*(A+1)*n.sqrt) := by
    exact scaled_class_count hn hJ (fun m hm => hsize m (hu hm))
      (fun m hm => hlower m (hu hm)) (hcard U hu)
  have h₂ : V.card * J ≤ 12*((B+1)*K)^3 * (4*(A+1)*n.sqrt) := by
    refine large_class_count hn hp hk hcube (fun m hm => hsf m (hv hm))
      (fun m hm => ht m (hv hm)) (fun m hm => hsize m (hv hm)) ?_
      (fun m hm => htest m (hv hm)) (hcard V hv)
    intro m hm
    rw [mul_pow,← pow_mul, mul_comm]
    exact le_of_not_ge (mem_filter.mp hm).2
  have he : U.card + V.card = S.card := card_filter_add_card_filter_not small
  rw [← he,add_mul,add_mul]
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul_right _ hd)) h₂


/-- The square-root estimate with unit scale. -/
theorem sharp_class_count (hn : 0 < n)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hcube : 192*(A*n)^2 ≤ P.card^3)
    (hsmall : ∀ D : Finset ℤ, (∀ z ∈ D, Squarefree z ∧ z.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ z ∈ D, ∀ p ∈ P, chi z p = 1) → D.card ≤ C)
    (hsf : ∀ m ∈ S, Squarefree (d m)) (ht : ∀ m ∈ S, 0 < t m)
    (hsize : ∀ m ∈ S, (d m).natAbs * (t m)^2 ≤ A*n)
    (htest : ∀ m ∈ S, ∀ p ∈ P, chi (d m) p = 1)
    (hcard : ∀ U ⊆ S, ∀ R : ℕ, (∀ m ∈ U, t m ≤ R) → U.card ≤ (U.image d).card * (2*R)) :
    S.card ≤ (C + 12*((B+1)*K)^3) * (4*(A+1)*n.sqrt) := by
  have he := sharp_class_count_scaled (J := 1) (C := C) (by decide) hn hp hk hcube
    (by simpa only [one_pow,one_mul] using hsmall) hsf ht hsize
    (fun m hm => by rw [one_pow]; exact Int.natAbs_pos.mpr (hsf _ (hm)).ne_zero)
    htest hcard
  rwa [mul_one] at he

variable {T : Finset ℤ} {a δ : ℤ} {b : ℕ}

/-- Per-twist count obtained by extracting the actual signed squarefree
part of the linear discriminant expression for each degree. -/
theorem sharp_card_of_tests (hδ : δ ∈ T) (hd : δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : 0 < n) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ B*n)
    (hk : n ≤ K*(Nat.log 2 n+1)*P.card) (hcube : 192*(height T a b*n)^2 ≤ P.card^3)
    (hsmall : ∀ D : Finset ℤ, (∀ z ∈ D, Squarefree z ∧ z.natAbs ≤ (Nat.log 2 n+1)^6) →
      (∀ z ∈ D, ∀ p ∈ P, chi z p = 1) → D.card ≤ C)
    (hS : ∀ m ∈ S, 2 ≤ m ∧ m ≤ 2*n)
    (hloc : ∀ m ∈ S, Tests a δ b P m) :
    S.card ≤ (C + 12*((B+1)*K)^3) * (4*(height T a b+1)*n.sqrt) := by
  have hP : P.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hn.trans_le hk))
  obtain ⟨q,hq⟩ := hP
  have hne (m : ℕ) (hm : m ∈ S) : δ * discSign m * a * (a + b*(m:ℤ)) ≠ 0 := by
    obtain ⟨j,w,_⟩ := hloc m hm q hq
    have hs : discSign m ≠ 0 := Int.natAbs_ne_zero.mp (by rw [discSign_abs]; decide)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd hs) ha) (w.denominator_ne le_rfl)
  choose! d t hsf ht he using fun m hm => signed_factor (hne m hm)
  refine sharp_class_count hn hp hk hcube hsmall hsf ht ?_ ?_ ?_
  · intro m hm
    have h := numerator_le hδ hn (hS m hm).2 (a := a) (b := b)
    rwa [he m hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  · intro m hm p hp'
    obtain ⟨j,w,hw⟩ := hloc m hm p hp'
    have ho := w.prime.eq_two_or_odd'.resolve_left
      (ne_of_gt (lt_of_le_of_lt (hS m hm).1 w.large))
    rw [chi_prime w.prime ho]
    exact w.symbol_test (hS m hm).1 (he m hm) hw
  · exact fun _ hu _ hr => card_of_bounded_roots hd ha hb
      (fun m hm => ht m (hu hm)) hr (fun m hm => he m (hu hm))

/-- Uniformity is retained after summing over all possible field twists. -/
theorem eventual_sharp_local_bound (hT : ∀ δ ∈ T, δ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hsmall : SmallClassBound B K) :
    ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ B*n) →
      n ≤ K*(Nat.log 2 n+1)*P.card → ∀ S : Finset ℕ, (∀ m ∈ S, 2 ≤ m ∧ m ≤ 2*n) →
        (∀ m ∈ S, ∃ δ ∈ T, Tests a δ b P m) → S.card ≤ c*n.sqrt := by
  classical
  obtain ⟨C,hc⟩ := hsmall
  refine ⟨T.card * (C + 12*((B+1)*K)^3) * (4*(height T a b+1)),?_⟩
  filter_upwards [hc, eventually_cube (height T a b) K, eventually_gt_atTop 0] with n hw hg hn
  intro P hp hk S hS hloc
  let R (δ : ℤ) := S.filter (Tests a δ b P)
  have hu : S ⊆ T.biUnion R := by
    intro m hm
    obtain ⟨δ,hδ,ht⟩ := hloc m hm
    exact mem_biUnion.mpr ⟨δ,hδ,mem_filter.mpr ⟨hm,ht⟩⟩
  calc
    _ ≤ ∑ δ ∈ T, (R δ).card := (card_le_card hu).trans card_biUnion_le
    _ ≤ ∑ _ ∈ T, (C + 12*((B+1)*K)^3) * (4*(height T a b+1)*n.sqrt) := by
      refine sum_le_sum fun δ hδ => sharp_card_of_tests hδ (hT δ hδ) ha hb hn
        (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩) hk (hg P.card hk) (hw P hp hk) ?_ ?_
      · exact fun m hm => hS m (mem_filter.mp hm).1
      · exact fun m hm => (mem_filter.mp hm).2
    _ = _ := by rw [sum_const, smul_eq_mul]; ac_rfl

end TaylorGalois.Sieve
