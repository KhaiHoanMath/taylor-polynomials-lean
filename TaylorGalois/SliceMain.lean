import TaylorGalois.SliceGroup
import TaylorGalois.SliceProfile
import TaylorGalois.SieveRareMain

/-! # The numerical prime loss in Corollary 4.12

The number of permitted failures here is the one stated in the paper.
We only impose this condition eventually. The fixed-progression proof
does not recover the paper's explicit starting degree.
-/

namespace TaylorGalois.Slice
open PrimeSupply Sieve Reciprocal Central Finset Filter
open scoped Classical

variable {a : ℤ} {b c q r : ℕ} {v : ℕ → ℕ → ℚ}
variable (F : Type*) [Field F] [NumberField F] (h : Profile a b c q r)
include h

theorem Profile.windows (ha : a.natAbs.Coprime b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) (hl : Loss a b c q r v) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ((Icc n (n+n/200)).filter fun m => image (sectionRow F a b v m) ≠ ⊤).card ≤ K*n.sqrt := by
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ => (mem_twists.mp hδ).1.ne_zero
  have ha' : a ≠ 0 := fun hz => nonintegral ha h.large (hz.symm ▸ dvd_zero _)
  have hb := h.large
  obtain ⟨L,hL⟩ := h.supply
  obtain ⟨K,hK⟩ := robust_quarter hT ha' (show b ≠ 0 by omega) (b+1) L
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.groups F ha hv hl)
  refine ⟨K,?_⟩
  filter_upwards [hK,hL,h.good hl,eventually_ge_atTop (400*(a.natAbs+b+0+1)),
    eventually_ge_atTop N,eventually_ge_atTop ((twists F).sup Int.natAbs)]
    with n hw hcard hg hn hn' ht
  have hpr (p : ℕ) (hp : p ∈ packet b c q r n) : p.Prime ∧ n < p ∧ p ≤ (b+1)*n := by
    obtain ⟨j,w,_⟩ := h.index (C:=0) hp hn (le_refl n) (Nat.le_add_right _ _)
    exact ⟨w.prime,w.large,w.toWitness.size (by omega)⟩
  apply hw _ hpr hcard
  · intro m hm
    have := (mem_Icc.mp (mem_filter.mp hm).1).2
    omega
  intro m hm
  obtain ⟨hmem,hx⟩ := mem_filter.mp hm
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem
  obtain ⟨hi,hg',ho⟩ := hN m (hn'.trans h₁)
  have he := (Nat.even_or_odd m).resolve_right (fun h' => hx (ho h'))
  obtain ⟨δ,hδ,hsq⟩ := discriminant_twist (g:=row a b m (v m)) hi hg' hx
  have hz : a+b*(m:ℤ) ≠ 0 := fun h' => nonintegral ha hb ⟨-(m:ℤ), by linarith⟩
  have hsign : discSign m ≠ 0 := Int.natAbs_ne_zero.mp (by rw [discSign_abs]; decide)
  obtain ⟨d,t,hd,ht',hf⟩ := signed_factor
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hT δ hδ) hsign) ha') hz)
  obtain ⟨E,_,_,hE,hgood⟩ := hg m hmem
  refine ⟨δ,hδ,d,t,hd,ht',hf,E,hE,?_⟩
  intro p hp hp'
  obtain ⟨j,w,hj,hcop,_⟩ := h.index (C:=0) hp hn h₁ h₂
  have hδ' : ¬(p:ℤ) ∣ δ := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (hT δ hδ))
      ((le_sup hδ).trans_lt (ht.trans_lt (hpr _ hp).2.1))
  exact w.toWitness.weighted_symbol (by omega) (hv m (by omega)) (hgood p hp j hj hp')
    (Nat.coprime_two_right.mp (hcop.of_dvd_right h.even)) he hδ' hsq hf


theorem Profile.conclusions (ha : a.natAbs.Coprime b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) (hl : Loss a b c q r v) :
    LargeWithCount F (sectionRow F a b v) := by
  have hg := h.groups F ha hv hl
  obtain ⟨K,hK⟩ := h.windows F ha hv hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 hK
  refine ⟨hg,⟨(globalConst N K 200:ℝ)+1,by positivity,?_⟩,?_⟩
  · intro X hX
    have ht := Nat.cast_le (α:=ℝ) |>.mpr (global_sqrt_bound (by decide) hN ⌊X⌋₊)
    rw [Nat.cast_mul] at ht
    refine ht.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    exact Real.le_sqrt_of_sq_le (le_trans (by exact_mod_cast Nat.sqrt_le' ⌊X⌋₊) (Nat.floor_le hX))
  · apply triple_of_windows (c:=K) (N:=N) (by decide : 0 < 200)
    · exact fun n hn => (hN n hn).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right K (by positivity : 0 < (Nat.log 2 n+1)^3)))
    · filter_upwards [hg,h.total,eventually_ge_atTop (400*(a.natAbs+b+0+1))] with n h₁ h₂ hn
      have hs : (packet b c q r n).Nonempty := by
        by_contra! he
        rw [he,mass,sum_empty] at h₂
        have := h.positive
        exact h₂.not_ge (by positivity)
      obtain ⟨p,hp⟩ := hs
      obtain ⟨j,w,_⟩ := h.index (C:=0) hp hn (le_refl n) (Nat.le_add_right _ _)
      refine ⟨h₁.1.separable,?_⟩
      rw [sectionRow,Polynomial.natDegree_map,w.toWitness.degree (hv n (by omega))]
      omega

omit h in
/-- Numerical loss in the specified residue classes of the paper. -/
theorem numerical_loss (ha : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0)
    (hl : Loss a b (Extremal.scale a b) (modulus b) r v)
    (hu : r.Coprime (modulus b))
    (hr : (Extremal.scale a b:ℤ)*r ≡ a+b [ZMOD (base b:ℤ)])
    (h3 : ¬3 ∣ base b → ¬ (3:ℤ) ∣ (Extremal.scale a b:ℤ)*r - a) :
    LargeWithCount F (sectionRow F a b v) :=
  (profile_of_residue ha hb hu hr h3).conclusions F ha hv hl

end TaylorGalois.Slice
