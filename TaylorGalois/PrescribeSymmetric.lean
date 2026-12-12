import TaylorGalois.PrescribeMoments

/-!
# A simultaneous symmetric-group criterion by interpolation

Use a set of ordered pairs J containing one orientation of every
pair of roots within each fibre. The product of differences for J
is a product of Vandermondes. Roots inherited from older fibres may
have weight zero. Omitting any positive-weight pair makes the degree
strictly less than the degree of the Vandermonde product.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset Equiv

variable {ι : Type*} [DecidableEq ι] {x : ι → ℕ → ℂ} {J E : Finset (ι × ι)}
    {G : Finset (Perm ι)} {e : Perm ι → ℂ} {w : ι → ℕ} {z : ι → ℂ}

private theorem weighted_ratio {a : ι × ι} {K : Finset (ι × ι)} {σ : Perm ι}
    (hl : ∀ i, Tendsto (fun k : ℕ => x i k / (k:ℂ)^(w i)) atTop (𝓝 (z i)))
    (hw : w a.1 = w a.2) (hσ : w (σ a.1) = w a.1) (hne : z a.1 ≠ z a.2) :
    Tendsto (fun k => (if a ∈ K then x (σ a.1) k else 1) / (x a.1 k - x a.2 k)) atTop
      (𝓝 ((if a ∈ K then z (σ a.1) else (0:ℂ)^w a.1) / (z a.1 - z a.2))) := by
  have ha := hl a.2
  rw [← hw] at ha
  have h : Tendsto (fun k => (if a ∈ K then x (σ a.1) k else 1) / (k:ℂ)^w a.1)
      atTop (𝓝 (if a ∈ K then z (σ a.1) else (0:ℂ)^w a.1)) := by
    by_cases hK : a ∈ K
    · simp only [if_pos hK,← hσ]
      exact hl _
    · simpa only [if_neg hK,one_div,inv_pow] using (inv_nat_tendsto.pow (w a.1))
  refine (h.div ((hl a.1).sub ha) (sub_ne_zero.mpr hne)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Pi.div_apply,← sub_div,div_div_div_cancel_right₀ (pow_ne_zero _ hkn)]

theorem moment_ratio_zero (hl : ∀ i, Tendsto (fun k : ℕ => x i k / (k:ℂ)^(w i)) atTop (𝓝 (z i)))
    (hw : ∀ a ∈ J, w a.1 = w a.2) (hG : ∀ σ ∈ G, ∀ i, w (σ i) = w i)
    (hne : ∀ a ∈ J, z a.1 ≠ z a.2)
    (hE : E ⊆ J) (ho : ∃ a ∈ J, a ∉ E ∧ 0 < w a.1) (e : Perm ι → ℂ) :
    Tendsto (fun k => moment G e x E k / vand J x k) atTop (𝓝 0) := by
  obtain ⟨a,ha,h₁,h₂⟩ := ho
  have hs (σ : Perm ι) (hσ : σ ∈ G) :
      Tendsto (fun k => (e σ * ∏ a ∈ E, x (σ a.1) k) / vand J x k) atTop (𝓝 0) := by
    let y (a : ι × ι) :=
      (if a ∈ E then z (σ a.1) else (0:ℂ)^w a.1) / (z a.1 - z a.2)
    have ht : Tendsto (fun k => ∏ a ∈ J, (if a ∈ E then x (σ a.1) k else 1) /
        (x a.1 k - x a.2 k)) atTop (𝓝 (∏ a ∈ J, y a)) :=
      tendsto_finsetProd J fun i hi => weighted_ratio hl (hw i hi) (hG σ hσ _) (hne i hi)
    have hh : (∏ a ∈ J, y a) = 0 := prod_eq_zero ha
      (by simp [y,h₁,zero_pow h₂.ne'])
    rw [hh] at ht
    have hh' : J.filter (· ∈ E) = E := by ext i; simp; exact fun h => hE h
    have h := ht.const_mul (e σ)
    simp only [prod_div_distrib,← Finset.prod_filter,hh',mul_zero,← mul_div_assoc] at h
    exact h
  have hr := tendsto_finsetSum G hs
  simpa only [moment,sum_div,sum_const_zero] using hr

/-- A persistent orbit cannot omit the transposition singled out
by the directed edges E. This version takes the two integral invariants
explicitly, keeping the analytic proof independent of the splitting field. -/
theorem sparse_orbit (hx : ∀ i, Branch (x i))
    (hl : ∀ i, Tendsto (fun k : ℕ => x i k / (k:ℂ)^(w i)) atTop (𝓝 (z i)))
    (hw : ∀ a ∈ J, w a.1 = w a.2) (hG : ∀ σ ∈ G, ∀ i, w (σ i) = w i)
    (hne : ∀ a ∈ J, z a.1 ≠ z a.2)
    (hE : E ⊆ J) (ho : ∃ a ∈ J, a ∉ E ∧ 0 < w a.1)
    (h₁ : (1 : Perm ι) ∈ G) (he : e 1 ≠ 0)
    (h₂ : ∀ σ ∈ G, σ ≠ 1 → ∃ a ∈ E, σ a.1 = a.2)
    {D : ℂ[X]} (hd : Squarefree D) (hd' : ∀ᶠ k : ℕ in atTop, vand J x k ^ 2 = D.eval (k:ℂ))
    {s : ℕ → Prop}
    (hi : ∀ K ⊆ E, ∀ᶠ k in atTop, s k →
      (∃ a : ℤ, moment G e x K k * vand J x k = a) ∧
      (∃ b : ℤ, moment G e x K k * moment G e x K k = b)) :
    Sparse s := by
  classical
  by_contra hs
  have hd₀ : ∀ᶠ k in atTop, ∀ a ∈ J, x a.1 k ≠ x a.2 k := by
    apply (eventually_all_finset J).mpr
    intro a ha
    have hh := hl a.2
    rw [← hw a ha] at hh
    filter_upwards [((hl a.1).sub hh).eventually
      (eventually_ne_nhds (sub_ne_zero.mpr (hne a ha)))] with k hk
    intro h
    exact hk (by rw [h,sub_self])
  have hn : ∀ᶠ k in atTop, vand J x k ≠ 0 :=
    hd₀.mono fun k hk => prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (hk a ha)
  have hz : ∀ᶠ k in atTop, ∀ K ∈ E.powerset, moment G e x K k = 0 := by
    apply (eventually_all_finset E.powerset).mpr
    intro K hK
    have hk := mem_powerset.mp hK
    obtain ⟨a,ha,ha',ha''⟩ := ho
    exact moment_vanish (moment_branch hx) (vand_branch hx) hd hd' hn hs (hi K hk)
      (moment_ratio_zero hl hw hG hne (hk.trans hE) ⟨a,ha,fun h => ha' (hk h),ha''⟩ e)
  obtain ⟨k,hk,hk'⟩ := (hd₀.and hz).exists
  exact moment_obstruction h₁ he h₂ (fun a h => hk a (hE h))
    (fun K h => hk' K (mem_powerset.mpr h))

end TaylorGalois.Prescription.Specialization
