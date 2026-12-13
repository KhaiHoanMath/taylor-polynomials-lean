import TaylorGalois.PrimeSupplyFixed

/-! # An interior interval for the numerical loss in Corollary 4.12

The narrower interval 0.81 < cp/(bn) ≤ 0.82 leaves a margin at both
ends. Its indices stay between 0.80 and 0.83 of every degree m with
n ≤ m ≤ n + n/200. In particular m-j cannot divide the degree.
-/

namespace TaylorGalois.Slice
open Filter Finset PrimeSupply Reciprocal
open scoped Classical Topology

/-- The progression data. The final condition records the arithmetic
conclusion of the congruences used to select the progression. -/
structure Profile (a : ℤ) (b c q r : ℕ) : Prop where
  large : 2 ≤ b
  num : 0 < c
  small : c ≤ 2
  lt : c < b
  pos : 0 < q
  even : 2 ∣ q
  div : c ∣ q
  unit : r.Coprime q
  indices : ∀ p : ℕ, p ≡ r [MOD q] → ∃ i : ℤ, a + b*i = (c:ℤ)*p ∧ i.natAbs.Coprime q

noncomputable def start (b c : ℕ) : ℝ := 81*b/(100*c)
noncomputable def stop (b c : ℕ) : ℝ := 82*b/(100*c)
noncomputable def width (b c q : ℕ) : ℝ := (b:ℝ)/(100*c*q.totient)

noncomputable def packet (b c q r n : ℕ) :=
  band (r : ZMod q) (start b c) (stop b c) n

variable {a : ℤ} {b c q r m n p j C : ℕ} (h : Profile a b c q r)
include h

theorem Profile.positive : 0 < width b c q := by
  have := h.num
  have := h.large
  have hb : 0 < b := by omega
  have := Nat.totient_pos.mpr h.pos
  unfold width
  positivity

theorem Profile.endpoints : 0 < start b c ∧ start b c < stop b c := by
  have hc := h.num
  have hb := hc.trans h.lt
  unfold start stop
  exact ⟨by positivity,(div_lt_div_iff_of_pos_right (by positivity)).mpr
    (by linarith [Nat.cast_pos (α:=ℝ) |>.mpr hb])⟩

theorem Profile.mem (hp : p ∈ packet b c q r n) :
    p.Prime ∧ 81*b*n < 100*c*p ∧ 100*c*p ≤ 82*b*n ∧ p ≡ r [MOD q] := by
  have hc := h.num
  obtain ⟨hp,h₁,h₂,h₃⟩ := (mem_band _ h.endpoints.1 h.endpoints.2).mp hp
  unfold start at h₁
  unfold stop at h₂
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm (p:ℝ)] at h₁
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (p:ℝ)] at h₂
  exact ⟨hp,by exact_mod_cast h₁,by exact_mod_cast h₂,(ZMod.natCast_eq_natCast_iff _ _ _).mp h₃⟩

theorem Profile.limit :
    Tendsto (fun n => (∑ p ∈ packet b c q r n, Real.log p) / (n:ℝ))
      atTop (𝓝 (width b c q)) := by
  have : NeZero q := ⟨h.pos.ne'⟩
  have e : (stop b c-start b c)/(q.totient:ℝ) = width b c q := by
    unfold width stop start
    ring
  rw [← e]
  exact band_limit _ ((ZMod.isUnit_iff_coprime _ _).mpr h.unit) h.endpoints.1 h.endpoints.2


theorem Profile.index (hp : p ∈ packet b c q r n) (hn : 400*(a.natAbs+b+C+1) ≤ n)
    (hm : n ≤ m) (hm' : m ≤ n+n/200) :
    ∃ j, ShortWitness a b C m p j ∧ a+b*(j:ℤ) = (c:ℤ)*p ∧ j.Coprime q ∧ 80*m < 100*j := by
  obtain ⟨hp',hl,hu,hq⟩ := h.mem hp
  obtain ⟨i,hi,hcop⟩ := h.indices p hq
  have hc := h.num
  have hcb : 3*c ≤ 2*b := by have := h.small; have := h.lt; omega
  have hb' : 0 < (b:ℤ) := by have := h.large; omega
  have hlarge : m+C < p := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    have h₁ := Nat.mul_le_mul_right n hcb
    have h₂ := Nat.mul_le_mul_left c (show 100*(m+C) ≤ 110*n by omega)
    linarith only [h₁,h₂,hl,Nat.zero_le (c*n)]
  have ha : 400*a ≤ (b:ℤ)*n ∧ -(400*a) ≤ (b:ℤ)*n := by
    have : (n:ℤ) ≤ (b:ℤ)*n := le_mul_of_one_le_left (by omega) (by omega)
    omega
  have hi₁ : 80*(m:ℤ) < 100*i := by
    have hl' : 81*(b:ℤ)*n < 100*(c:ℤ)*p := by exact_mod_cast hl
    have hm₁ := mul_le_mul_of_nonneg_left (show 200*(m:ℤ) ≤ 201*(n:ℤ) by omega) hb'.le
    apply (mul_lt_mul_iff_right₀ hb').mp
    linarith only [hl',ha.1,hi,hm₁,mul_nonneg hb'.le (Nat.cast_nonneg (α:=ℤ) n)]
  have hi₂ : 100*i ≤ 83*(m:ℤ) := by
    have hu' : 100*(c:ℤ)*p ≤ 82*(b:ℤ)*n := by exact_mod_cast hu
    have hm₂ := mul_le_mul_of_nonneg_left (show (n:ℤ) ≤ m by omega) hb'.le
    apply (mul_le_mul_iff_right₀ hb').mp
    linarith only [hu',ha.2,hi,hm₂,mul_nonneg hb'.le (Nat.cast_nonneg (α:=ℤ) n)]
  have hit := Int.toNat_of_nonneg (show 0 ≤ i by omega)
  have hnd {x : ℕ} (hx : 0 < x) (hxp : x ≤ m) : ¬ (p:ℤ) ∣ x := fun he =>
    (show x < p by omega).not_ge (Nat.le_of_dvd hx (by exact_mod_cast he))
  have he : a+b*(i.toNat:ℤ) = (c:ℤ)*p := by rw [hit,hi]
  refine ⟨i.toNat,⟨⟨hp',by omega,hnd (by omega) (by omega),by omega,by omega,
    c,hnd hc (by have := h.lt; omega),he⟩,hlarge,by omega,by omega,by omega,?_⟩,he,?_,by omega⟩
  · rintro ⟨d,hd⟩
    rcases le_or_gt d 5 with h'|h' <;> have := Nat.mul_le_mul_left (m-i.toNat) h' <;> omega
  · rwa [show i.toNat = i.natAbs by omega]

end TaylorGalois.Slice
