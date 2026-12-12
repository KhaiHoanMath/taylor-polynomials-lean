import TaylorGalois.PrescribeSwaps

/-!
# A simultaneous Hilbert specialization criterion for symmetric groups

In a finite collection of labelled root sets, assume the coordinates
are meromorphic at infinity with distinct leading terms within each
row, of equal order there. The squared product of the Vandermondes
must be a squarefree polynomial in the integer parameter. Every
finite Galois action on these integral coordinates then contains
each independent transposition in every positive-weight row, outside
a sparse set of integer parameters. Rows of weight zero can encode
a finite auxiliary Galois extension to be fixed pointwise.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ρ]
    {x : ι → ℕ → ℂ} {r : ι → ρ} {w : ρ → ℕ} {z : ι → ℂ} {D : ℂ[X]}

def differenceProduct (r : ι → ρ) (x : ι → ℕ → ℂ) (k : ℕ) : ℂ :=
  ∏ a ∈ pairs r, (x a.1 k - x a.2 k)

structure SymmetricFamily (r : ι → ρ) (w : ρ → ℕ) (x : ι → ℕ → ℂ)
    (z : ι → ℂ) (D : ℂ[X]) : Prop where
  branch : ∀ i, Branch (x i)
  limits : ∀ i, Tendsto (fun k : ℕ => x i k / (k:ℂ)^(w (r i))) atTop (𝓝 (z i))
  distinct : ∀ i j, r i = r j → i ≠ j → z i ≠ z j
  squarefree : Squarefree D
  discr : ∀ᶠ k : ℕ in atTop, differenceProduct r x k = D.eval (k:ℂ)

private theorem SymmetricFamily.vand_square (h : SymmetricFamily r w x z D)
    {J : Finset (ι × ι)} (hj : ordered r J) :
    ∃ Q : ℂ[X], Squarefree Q ∧ ∀ᶠ k : ℕ in atTop, vand J x k ^ 2 = Q.eval (k:ℂ) := by
  let c := (-1:ℂ)^J.card
  have he : c*c = 1 := by rw [← sq,pow_right_comm];simp
  refine ⟨C c * D,h.squarefree.squarefree_of_dvd ⟨C c,?_⟩,?_⟩
  · rw [mul_right_comm,← map_mul,he,map_one,one_mul]
  filter_upwards [h.discr] with k hk
  rw [eval_mul,eval_C,← hk,differenceProduct,hj.product,← mul_assoc,he,one_mul]

theorem SymmetricFamily.nonzero (h : SymmetricFamily r w x z D) :
    ∀ᶠ k : ℕ in atTop, ∀ i j, r i = r j → i ≠ j → x i k ≠ x j k := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hh : r i = r j ∧ i ≠ j
  · have hj := h.limits j
    rw [← hh.1] at hj
    filter_upwards [((h.limits i).sub hj).eventually
      (eventually_ne_nhds (sub_ne_zero.mpr (h.distinct _ _ hh.1 hh.2)))] with k hk
    intro _ _ h
    exact hk (by rw [h,sub_self])
  · exact Eventually.of_forall (fun _ h h' => (hh ⟨h,h'⟩).elim)

def Compatible (r : ι → ρ) (x : ι → ℕ → ℂ) (G : Finset (Perm ι)) (k : ℕ) : Prop :=
  GaloisOrbit G (fun i => x i k) ∧ ∀ σ ∈ G, ∀ i, r (σ i) = r i

theorem SymmetricFamily.sparse_swap (h : SymmetricFamily r w x z D)
    {a b : ι} (hr : r a = r b) (hn : a ≠ b) (hw : 0 < w (r a)) :
    Sparse (fun k => ∃ G, Compatible r x G k ∧ swap a b ∉ G) := by
  classical
  obtain ⟨J,hJ,hab,hup⟩ := orient_for_swap hr hn
  obtain ⟨Q,hQ,hQ'⟩ := h.vand_square hJ
  have hv : ∀ᶠ k in atTop, vand J x k ≠ 0 := by
    filter_upwards [h.nonzero] with k hk
    exact prod_ne_zero_iff.mpr fun e he => sub_ne_zero.mpr (hk _ _ (hJ.mem he).1 (hJ.mem he).2)
  let bad (G : Finset (Perm ι)) (k : ℕ) := Compatible r x G k ∧ swap a b ∉ G
  have hb (G : Finset (Perm ι)) : Sparse (bad G) := by
    by_cases hh : ∃ k, bad G k
    · obtain ⟨k,⟨ho,hc⟩,hs⟩ := hh
      have hne : (orientationSign J 1 : ℂ) ≠ 0 := by
        have h : orientationSign J 1 ≠ 0 := fun h => by
          have := orientationSign_sq J (1 : Perm ι)
          simp [h] at this
        exact_mod_cast h
      refine sparse_orbit (G:=G) (e:=fun σ => (orientationSign J σ : ℂ)) (w:=w ∘ r)
        h.branch h.limits (fun e he => congrArg w (hJ.mem he).1)
        (fun σ hσ i => congrArg w (hc σ hσ i))
        (fun e he => h.distinct _ _ (hJ.mem he).1 (hJ.mem he).2)
        (erase_subset (a,b) J) ⟨(a,b),hab,notMem_erase _ _,hw⟩ ho.one hne
        (fun σ hσ hne => hup σ (hc σ hσ) hne (fun e => hs (e ▸ hσ))) hQ hQ' ?_
      intro K _
      filter_upwards [hv] with n hn
      intro hbad
      exact integral_moments hJ.1 (fun σ hσ => hJ.respects (hc σ hσ)) hbad.1.1 hn K
    · exact sparse_of_eventually (Eventually.of_forall (not_exists.mp hh))
  refine (sparse_union univ bad (fun G _ => hb G)).mono ?_
  rintro k ⟨G,hG⟩
  exact ⟨G,mem_univ _,hG⟩

/-- Every positive-weight row admits independent swaps, on the same
unbounded set of good specializations. -/
theorem SymmetricFamily.simultaneous (h : SymmetricFamily r w x z D) :
    Sparse (fun k => ¬ ∀ G, Compatible r x G k → ∀ i j, r i = r j → 0 < w (r i) →
        swap i j ∈ G) := by
  classical
  let J := (pairs r).filter (fun a => 0 < w (r a.1))
  let bad (a : ι × ι) (k : ℕ) := ∃ G, Compatible r x G k ∧ swap a.1 a.2 ∉ G
  have hs (a : ι × ι) (ha : a ∈ J) : Sparse (bad a) := by
    obtain ⟨hi,hj⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
    exact h.sparse_swap h₁ h₂ hj
  apply (sparse_union J bad hs).mono
  intro k hk
  push Not at hk
  obtain ⟨G,hG,i,j,he,hw,hn⟩ := hk
  have hij : i ≠ j := by
    rintro rfl
    rw [swap_self] at hn
    exact hn hG.1.one
  exact ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he,hij⟩,hw⟩,G,hG,hn⟩

end TaylorGalois.Prescription.Specialization
