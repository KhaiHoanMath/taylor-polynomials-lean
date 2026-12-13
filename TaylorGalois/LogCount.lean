import TaylorGalois.PolylogPrimes
import TaylorGalois.SieveSharpMain

/-!
# Counting the exceptional square classes of logarithmic sections

The same set of primes tests every degree in [n, n+n/8].  A squarefree
part d and a positive root t determine the degree once the twist is fixed.
The constant below is independent of the lower bound J² on |d|.
-/

open Filter Finset
open scoped Classical
namespace TaylorGalois.Polylog
open Sieve

private theorem many_primes {n : ℕ} (hn : 2^82 ≤ n) :
    2^(n/1024) < ∏ p ∈ primes n, p := by
  let s := (range (5*n/6+1)).filter Nat.Prime
  have h₁ : s.filter (fun p => p ≤ n/2) = (range (n/2+1)).filter Nat.Prime := by
    ext p
    simp only [s,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨by omega,hp⟩
    · rintro ⟨h,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩
  have h₂ : s.filter (fun p => ¬p ≤ n/2) = primes n := by
    ext p
    simp only [s,primes,mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨⟨h,hp⟩,h'⟩; exact ⟨⟨by omega,by omega⟩,hp⟩
    · rintro ⟨⟨h,h'⟩,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩
  have he : primorial (5*n/6) = primorial (n/2) * ∏ p ∈ primes n, p := by
    change (∏ p ∈ s,p) = _
    rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ n/2), h₁, h₂, primorial]
  have hb := Primes.prime_lower (show 2^80 ≤ 5*n/6 by omega)
  rw [he] at hb
  by_contra! hc
  have h := lt_of_lt_of_le hb (Nat.mul_le_mul (primorial_le_four_pow _) hc)
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,← pow_add] at h
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- The first prime interval, used in all odd weights. -/
def Pass (m : ℕ) (d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → m < 2*p → p < m → chi d p = 1

/-- The second interval, used to discard the principal class in higher odd weights. -/
def Extra (m : ℕ) (d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → m < 3*p → 2*p < m → chi (-d) p = 1

def Candidate (J m : ℕ) (δ : ℤ) : Prop :=
  ∃ (d : ℤ) (t : ℕ), Squarefree d ∧ 0 < t ∧
    δ.natAbs*m = d.natAbs*t^2 ∧ J^2 ≤ d.natAbs ∧ Pass m d

private theorem bounded_roots {S : Finset ℕ} {δ : ℤ} {d : ℕ → ℤ} {t : ℕ → ℕ} {R : ℕ}
    (hδ : δ ≠ 0) (ht : ∀ m ∈ S, 0 < t m) (hr : ∀ m ∈ S, t m ≤ R)
    (he : ∀ m ∈ S, δ.natAbs*m = (d m).natAbs*(t m)^2) :
    S.card ≤ (S.image d).card * (2*R) := by
  have h : S.card ≤ (S.image d ×ˢ Icc 1 R).card := by
    apply card_le_card_of_injOn (fun m => (d m,t m))
    · intro m hm
      exact mem_product.mpr ⟨mem_image_of_mem _ hm,mem_Icc.mpr ⟨ht m hm,hr m hm⟩⟩
    · intro m hm l hl heq
      obtain ⟨hd,ht'⟩ := Prod.mk.inj heq
      apply Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hδ)
      rw [he m hm,he l hl,hd,ht']
  rw [card_product,Nat.card_Icc] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

variable {T : Finset ℤ} {Bad : ℕ → Prop}

theorem candidate_scale (hT : ∀ δ ∈ T, δ ≠ 0) :
    ∃ c : ℕ, ∀ J₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ J Z : ℕ, 0 < J →
      ((J = J₀ ∧ Z = J) ∨ Z = (Nat.log 2 n+1)^3*J) → ∀ S ⊆ Icc n (n+n/8),
      (∀ m ∈ S, ∃ δ ∈ T, Candidate Z m δ) → S.card * J ≤ c*n.sqrt := by
  let A := T.sup Int.natAbs * 2
  let c := (256*2048*1 + 12*((1+1)*2048)^3) * (4*(A+1))
  refine ⟨T.card*c,fun J₀ => ?_⟩
  filter_upwards [small_classes_above_half 1 2048 (J₀^2), eventually_cube A 2048,
    eventually_ge_atTop (2^82)] with n hw hg hn
  let P := primes (n+n/8)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ n < 2*p ∧ p ≤ 1*n := by
    obtain ⟨hl,hu,hpr⟩ := mem_primes.mp h
    exact ⟨hpr,by omega,by omega⟩
  have hk : n ≤ 2048*(Nat.log 2 n+1)*P.card := by
    apply Reciprocal.count_of_prime_product (b:=0) (by omega) _ (fun p h => (hp _ h).2.2)
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : n/1024 ≤ (n+n/8)/1024))
      (many_primes (by omega))
  intro J Z hJ hcase S hS hloc
  let R (δ : ℤ) := S.filter fun m => Candidate Z m δ
  have hu : S ⊆ T.biUnion R := by
    intro m hm
    obtain ⟨δ,hδ,hδ'⟩ := hloc m hm
    exact mem_biUnion.mpr ⟨δ,hδ,mem_filter.mpr ⟨hm,hδ'⟩⟩
  have hbound (δ : ℤ) (hδ : δ ∈ T) : (R δ).card*J ≤ c*n.sqrt := by
    have hg' (m : ℕ) (hm : m ∈ R δ) : Candidate Z m δ := (mem_filter.mp hm).2
    unfold Candidate at hg'
    choose! d t hsf ht he hl htest using hg'
    unfold c
    rw [mul_assoc]
    have size (m : ℕ) (hm : m ∈ R δ) : (d m).natAbs * (t m)^2 ≤ A*n := by
      obtain ⟨_,hm'⟩ := mem_Icc.mp (hS (mem_filter.mp hm).1)
      rw [← he m hm,show A * n = T.sup Int.natAbs * (2*n) by unfold A; ring]
      exact Nat.mul_le_mul (le_sup hδ) (by omega)
    have test (m : ℕ) (hm : m ∈ R δ) (p : ℕ) (h : p ∈ P) : chi (d m) p = 1 := by
      obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp (hS (mem_filter.mp hm).1)
      obtain ⟨hl',hu',hpr⟩ := mem_primes.mp h
      exact htest m hm p hpr (by omega) (by omega)
    have hp' (p : ℕ) (h : p ∈ P) := And.intro (hp p h).1 (hp p h).2.2
    rcases hcase with ⟨rfl,rfl⟩ | rfl
    · exact sharp_class_count_scaled hJ (by omega : 0 < n) hp' hk (hg P.card hk)
        (hw P hp hk) hsf ht size hl test (fun _ hu' _ hr => bounded_roots (hT δ hδ)
          (fun m hm => ht m (hu' hm)) hr (fun m hm => he m (hu' hm)))
    · exact (large_class_count (J:=J) (by omega : 0 < n) hp' hk (hg P.card hk)
        hsf ht size hl test (fun _ hr => bounded_roots (hT δ hδ) ht hr he)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  calc
    _ ≤ (∑ δ ∈ T, (R δ).card) * J := Nat.mul_le_mul_right _
      ((card_le_card hu).trans card_biUnion_le)
    _ = ∑ δ ∈ T, (R δ).card * J := sum_mul _ _ _
    _ ≤ ∑ _ ∈ T, c*n.sqrt := sum_le_sum hbound
    _ = _ := by rw [sum_const, smul_eq_mul]; ring

theorem candidate_windows (hT : ∀ δ ∈ T, δ ≠ 0) :
    ∃ c : ℕ, ∀ J : ℕ, 0 < J → ∀ᶠ n : ℕ in atTop, ∀ S ⊆ Icc n (n+n/8),
      (∀ m ∈ S, ∃ δ ∈ T, Candidate J m δ) → S.card * J ≤ c*n.sqrt := by
  obtain ⟨c,hc⟩ := candidate_scale hT
  exact ⟨c,fun J hJ => (hc J).mono fun _ h => h J J hJ (.inl ⟨rfl,rfl⟩)⟩

theorem candidate_count (hT : ∀ δ ∈ T, δ ≠ 0)
    (h : ∀ᶠ m in atTop, Bad m → ∃ δ ∈ T, Candidate 1 m δ) :
    ∃ C : ℕ, ∀ X : ℕ, ((Icc 1 X).filter Bad).card ≤ C*X.sqrt := by
  obtain ⟨c,hc⟩ := candidate_windows hT
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc 1 (by decide))
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨globalConst (max N M) c 8, global_sqrt_bound (by decide) ?_⟩
  intro n hn
  rw [← mul_one ((Icc n (n+n/8)).filter Bad).card]
  exact hN n (by omega) _ (filter_subset _ _) fun m hm =>
    hM m (by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega) (mem_filter.mp hm).2

end TaylorGalois.Polylog
