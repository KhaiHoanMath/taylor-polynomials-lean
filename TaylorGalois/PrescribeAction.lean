import TaylorGalois.PrescribeSymmetric
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# The Galois action on alternating moments

Use a finite directed set J, with one orientation chosen for every
unordered pair within a row. Its product V is a Vandermonde up to
sign. For a Galois orbit, MV is a sum over that orbit, so it is
fixed. Since V² is also fixed, M² is fixed as well.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

variable {ι : Type*} [DecidableEq ι] {J : Finset (ι × ι)} {σ : Perm ι}

def oriented (J : Finset (ι × ι)) : Prop :=
  ∀ a ∈ J, a.swap ∉ J

def respects (J : Finset (ι × ι)) (σ : Perm ι) : Prop :=
  ∀ a ∈ J, (σ a.1,σ a.2) ∈ J ∨ (σ a.2,σ a.1) ∈ J

def reindex (J : Finset (ι × ι)) (σ : Perm ι) (a : ι × ι) : ι × ι :=
  if (σ a.1,σ a.2) ∈ J then (σ a.1,σ a.2) else (σ a.2,σ a.1)

private lemma reindex_mem (h : respects J σ) (a : ι × ι) (ha : a ∈ J) :
    reindex J σ a ∈ J := by
  unfold reindex
  split
  · assumption
  · exact (h a ha).resolve_left (by assumption)

private lemma reindex_inv (h : oriented J) (σ : Perm ι) (a : ι × ι) (ha : a ∈ J) :
    reindex J σ⁻¹ (reindex J σ a) = a := by
  rcases a with ⟨i,j⟩
  have h' : (j,i) ∉ J := h _ ha
  unfold reindex
  split <;> simp [ha,h']

def orientationSign (J : Finset (ι × ι)) (σ : Perm ι) : ℤ :=
  ∏ a ∈ J, if (σ a.1,σ a.2) ∈ J then (1:ℤ) else -1

theorem orientationSign_sq (J : Finset (ι × ι)) (σ : Perm ι) :
    orientationSign J σ ^ 2 = 1 := by
  rw [orientationSign,← prod_pow]
  exact prod_eq_one fun i _ => by split <;> norm_num

def alternatingProduct {F : Type*} [Field F] (J : Finset (ι × ι)) (y : ι → F) : F :=
  ∏ a ∈ J, (y a.1 - y a.2)

theorem alternating_permute {F : Type*} [Field F] (h : oriented J)
    (hσ : respects J σ) (hσ' : respects J σ⁻¹) (y : ι → F) :
    alternatingProduct J (y ∘ σ) = (orientationSign J σ : F) * alternatingProduct J y := by
  have he : (∏ a ∈ J, (y (reindex J σ a).1 - y (reindex J σ a).2)) = alternatingProduct J y := by
    unfold alternatingProduct
    exact prod_nbij' (reindex J σ) (reindex J σ⁻¹) (reindex_mem hσ) (reindex_mem hσ')
      (reindex_inv h σ) (by simpa only [inv_inv] using reindex_inv h σ⁻¹) (fun _ _ => rfl)
  rw [← he,orientationSign,Int.cast_prod,← prod_mul_distrib]
  unfold alternatingProduct
  refine prod_congr rfl ?_
  intro a _
  unfold reindex
  split <;> simp

private theorem fixed_integral {F : Type*} [Field F] [Algebra ℚ F]
    [IsGalois ℚ F] {v : F} (hi : IsIntegral ℤ v)
    (hf : ∀ φ : F ≃ₐ[ℚ] F, φ v = v) : ∃ z : ℤ, v = z := by
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨q,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) v).mpr hf
  have hq := (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hi
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨z,by simp⟩

/-- A finite group of permutations contains the Galois action on
integral coordinates in a Galois extension. -/
structure GaloisOrbit (G : Finset (Perm ι)) (u : ι → ℂ) : Prop where
  one : 1 ∈ G
  mul : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ ∈ G
  inv : ∀ σ ∈ G, σ⁻¹ ∈ G
  realization : ∃ F : IntermediateField ℚ ℂ, IsGalois ℚ F ∧
    ∃ y : ι → F, (∀ i, (y i : ℂ) = u i) ∧ (∀ i, IsIntegral ℤ (y i)) ∧
    ∀ φ : F ≃ₐ[ℚ] F, ∃ τ ∈ G, ∀ i, φ (y i) = y (τ i)

variable {G : Finset (Perm ι)} {x : ι → ℕ → ℂ}

omit [DecidableEq ι] in
private theorem orbit_sum {F : Type*} [Field F] [Algebra ℚ F] {y : ι → F}
    (hG : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ ∈ G) (hGi : ∀ σ ∈ G, σ⁻¹ ∈ G)
    (K : Finset (ι × ι)) (φ : F ≃ₐ[ℚ] F) (hφ : ∃ τ ∈ G, ∀ i, φ (y i) = y (τ i)) :
    φ (∑ σ ∈ G, alternatingProduct J (y ∘ σ) * ∏ a ∈ K, y (σ a.1)) =
       ∑ σ ∈ G, alternatingProduct J (y ∘ σ) * ∏ a ∈ K, y (σ a.1) := by
  obtain ⟨τ,hτ,hτ'⟩ := hφ
  rw [map_sum]
  refine sum_bij (fun σ _ => τ*σ) (fun _ h => hG _ hτ _ h)
    (fun _ _ _ _ e => mul_left_cancel e)
    (fun ρ h => ⟨τ⁻¹*ρ,hG _ (hGi _ hτ) _ h,by simp⟩) ?_
  intro σ _
  simp only [alternatingProduct,map_mul,map_prod,map_sub,Function.comp_apply,hτ',Perm.mul_apply]

theorem integral_moments (h : oriented J) (hr : ∀ σ ∈ G, respects J σ)
    {k : ℕ} (ho : GaloisOrbit G (fun i => x i k)) (hn : vand J x k ≠ 0)
    (K : Finset (ι × ι)) :
    let M := moment G (fun σ => (orientationSign J σ : ℂ)) x K k
    (∃ a : ℤ, M * vand J x k = a) ∧ (∃ b : ℤ, M * M = b) := by
  obtain ⟨F,hgal,y,hy,hi,hφ⟩ := ho.realization
  let V := alternatingProduct J y
  let M := ∑ σ ∈ G, (orientationSign J σ : F) * ∏ a ∈ K, y (σ a.1)
  have hv : F.val V = vand J x k := by
    simp only [V,alternatingProduct,vand,map_prod,map_sub]
    exact prod_congr rfl fun a _ => congrArg₂ (· - ·) (hy _) (hy _)
  have hm : F.val M = moment G (fun σ => (orientationSign J σ : ℂ)) x K k := by
    simp only [M,moment,map_sum,map_mul,map_prod,map_intCast]
    exact sum_congr rfl fun σ _ => congrArg _ (prod_congr rfl fun a _ => hy _)
  have hne : V ≠ 0 := fun e => hn (by rw [← hv,e,map_zero])
  have hiv : IsIntegral ℤ V := IsIntegral.prod _ fun _ _ => (hi _).sub (hi _)
  have him : IsIntegral ℤ M := IsIntegral.sum _ fun _ _ =>
    (isIntegral_intCast _).mul (IsIntegral.prod _ fun _ _ => hi _)
  have hs (σ : Perm ι) (hσ : σ ∈ G) := alternating_permute h (hr σ hσ) (hr _ (ho.inv σ hσ)) y
  have hmv (φ : F ≃ₐ[ℚ] F) : φ (M * V) = M * V := by
    have he : M * V = ∑ σ ∈ G, alternatingProduct J (y ∘ σ) * ∏ a ∈ K, y (σ a.1) := by
      unfold M V
      rw [sum_mul]
      exact sum_congr rfl fun σ hσ => by rw [hs σ hσ,mul_right_comm]
    rw [he]
    exact orbit_sum ho.mul ho.inv K φ (hφ φ)
  have hvv (φ : F ≃ₐ[ℚ] F) : φ (V * V) = V * V := by
    obtain ⟨τ,hτ,ht⟩ := hφ φ
    have he : φ V = (orientationSign J τ : F) * V := by
      rw [← show alternatingProduct J (y ∘ τ) = _ from hs τ hτ]
      simp only [V,alternatingProduct,map_prod,map_sub,ht,Function.comp_apply]
    rw [map_mul,he,← sq,mul_pow,← Int.cast_pow,orientationSign_sq,Int.cast_one,one_mul,sq]
  have hmm (φ : F ≃ₐ[ℚ] F) : φ (M * M) = M * M := by
    apply mul_right_cancel₀ (mul_ne_zero hne hne)
    calc
      _ = φ (M * V) * φ (M * V) := by
        conv_lhs => rhs; rw [← hvv φ]
        rw [← map_mul,← map_mul]
        congr 1
        ring
      _ = _ := by rw [hmv];ring
  obtain ⟨a,ha⟩ := fixed_integral (him.mul hiv) hmv
  obtain ⟨b,hb⟩ := fixed_integral (him.mul him) hmm
  dsimp only
  rw [← hm,← hv,← map_mul,← map_mul,ha,hb,map_intCast,map_intCast]
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

end TaylorGalois.Prescription.Specialization
