import TaylorGalois.PrimeSupplyWeighted
import TaylorGalois.SieveRareLocal

/-!
# A square-root estimate with subexponentially many lost prime factors

Only the constant, leading and distinguished weights have to be units.
The other weights merely have to be integral. The losses may vary
independently in different rows of the same short interval.
-/

namespace TaylorGalois.Reciprocal
open PrimeSupply Sieve Finset Filter Central
open scoped Classical

variable {a : ℤ} {b c n m p j : ℕ} {u : ℕ → ℚ} {v : ℕ → ℕ → ℚ}

theorem Witness.weighted_symbol (w : Witness a b m p j)
    {δ d : ℤ} {t : ℕ} (hm : 2 ≤ m) (hu : ∀ i ≤ m, u i ≠ 0)
    (hv : GoodWeights m p j u) (hj : Odd j) (he : Even m) (hδ : ¬ (p:ℤ) ∣ δ)
    (hsq : IsSquare ((δ:ℚ) * (row a b m u).discr))
    (hf : δ * discSign m * a * (a + b*(m:ℤ)) = d * (t:ℤ)^2) : chi d p = 1 := by
  have : Fact p.Prime := ⟨w.prime⟩
  have hk : Odd (m-j) := by
    have := w.le
    obtain ⟨l,hl⟩ := he
    obtain ⟨r,hr⟩ := hj
    exact ⟨l-r-1,by omega⟩
  have hd := w.degree hu
  have hh := Reciprocal.local_square (w.twoEdge_weights hu hv) (hd.trans_lt w.large) hj
    (by rwa [hd]) hδ hsq
  rw [hd] at hh
  rw [chi_prime w.prime (w.prime.odd_of_ne_two (ne_of_gt (hm.trans_lt w.large)))]
  exact w.symbol_test hm hf hh

variable (F : Type*) [Field F] [NumberField F]

theorem Rare.windows (hr : Rare a b c v) (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop,
      ((Icc n (n+n/200)).filter fun m => image (sectionRow F a b v m) ≠ ⊤).card ≤ K*n.sqrt := by
  have hT : ∀ δ ∈ twists F, δ ≠ 0 := fun _ hδ => (mem_twists.mp hδ).1.ne_zero
  have ha : a ≠ 0 := fun hz => nonintegral h hb (hz.symm ▸ dvd_zero _)
  let H := allowance (b+1) 2048
  have hH : 0 < H := by unfold H allowance; omega
  obtain ⟨K,hK⟩ := robust_windows hT ha (by omega : b ≠ 0) (b+1) 2048
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hr.eventually_large F h hb hv).and
    (hr (4*2048*H) (by positivity)))
  refine ⟨K,?_⟩
  filter_upwards [hK,odd_supply h hb c,eventually_ge_atTop a.natAbs,eventually_ge_atTop (b+1),
    eventually_ge_atTop N, eventually_ge_atTop ((twists F).sup Int.natAbs)]
    with n hwin hs ha' hb' hn hT'
  obtain ⟨P,hl,hp⟩ := hs
  have hp' : ∀ p ∈ P, p.Prime ∧ n < p ∧ p ≤ (b+1)*n := by
    intro p h'
    obtain ⟨j,w,-⟩ := (hp _ h').2
    exact ⟨w.prime,w.large,w.size ha'⟩
  have hk := count_of_prime_product hb' hl fun p h' => (hp' _ h').2.2
  apply hwin P hp' hk
  · intro m hm
    have := (mem_Icc.mp (mem_filter.mp hm).1).2
    omega
  intro m hm
  obtain ⟨hmem,hx⟩ := mem_filter.mp hm
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hmem
  obtain ⟨⟨hi,hg,ho⟩,E,hE,hprod,hw⟩ := hN m (hn.trans h₁)
  have he := (Nat.even_or_odd m).resolve_right (fun h' => hx (ho h'))
  obtain ⟨δ,hδ,hsq⟩ := discriminant_twist hi hg hx
  have hz : a + b*(m:ℤ) ≠ 0 := fun h' => nonintegral h hb ⟨-(m:ℤ),by linarith⟩
  have hsign : discSign m ≠ 0 := Int.natAbs_ne_zero.mp (by rw [discSign_abs]; decide)
  obtain ⟨d,t,hd,ht,hf⟩ := signed_factor
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (hT δ hδ) hsign) ha) hz)
  refine ⟨δ,hδ,d,t,hd,ht,hf,E,rare_size (by omega : 2 ≤ n) (by omega : m ≤ 2*n)
    (by decide) hH hk (fun _ h' => h₁.trans_lt (hE _ h').2) hprod,?_⟩
  intro p hp₁ hp₂
  obtain ⟨hd',j,w,hj⟩ := hp p hp₁
  have w' := w.extend h₁ (by omega : m < p)
  have hδ' : ¬(p:ℤ) ∣ δ := by
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (hT δ hδ))
      ((le_sup hδ).trans_lt (hT'.trans_lt w.large))
  exact w'.weighted_symbol (by omega) (hv m (by omega)) (hw p j (by omega) hp₂ w') hj he hδ' hsq hf

theorem Rare.count (hr : Rare a b c v) (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hv : ∀ n, 1 ≤ n → ∀ i ≤ n, v n i ≠ 0) :
    ∃ K : ℕ, ∀ X : ℕ, ((Icc 1 X).filter fun m =>
      image (sectionRow F a b v m) ≠ ⊤).card ≤ K * X.sqrt := by
  obtain ⟨K,hK⟩ := hr.windows F h hb hv
  obtain ⟨N,hN⟩ := eventually_atTop.1 hK
  exact ⟨globalConst N K 200,global_sqrt_bound (by decide) hN⟩

end TaylorGalois.Reciprocal
