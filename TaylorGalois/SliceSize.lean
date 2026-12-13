import TaylorGalois.Slice
import TaylorGalois.ReciprocalWeights
import TaylorGalois.SieveRareLocal

/-! # Size and losses of a common prime interval -/

namespace TaylorGalois.Slice
open Filter Finset PrimeSupply Reciprocal
open scoped Classical Topology

variable {a : ℤ} {b c q r n p m : ℕ} {v : ℕ → ℕ → ℚ}

/-- For each row we may lose at most b n / (800 c φ(q) log n)
primes in the indicated progression. This is the allowance of §4.
The unit conditions are imposed only at the three vertices. -/
def Loss (a : ℤ) (b c q r : ℕ) (v : ℕ → ℕ → ℚ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ E : Finset ℕ,
    8 * Real.log m * E.card ≤ width b c q * m ∧
    ∀ p j : ℕ, p.Prime → 6*b*m < 8*c*p → 8*c*p ≤ 7*b*m →
      p ≡ r [MOD q] → a+b*(j:ℤ) = (c:ℤ)*p → p ∉ E → GoodWeights m p j (v m)

noncomputable def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, Real.log p

theorem mass_le (S : Finset ℕ) {x : ℝ} (hx : ∀ p ∈ S, Real.log p ≤ x) :
    mass S ≤ S.card*x := by
  simpa only [mass,sum_const,nsmul_eq_mul] using sum_le_sum hx

theorem mass_sub {S T : Finset ℕ} (h : T ⊆ S) : mass (S \ T) = mass S - mass T :=
  sum_sdiff_eq_sub h

theorem mass_mono {S T : Finset ℕ} (h : S ⊆ T) : mass S ≤ mass T := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i _ _
  by_cases hi : i = 0
  · simp [hi]
  exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hi)

theorem mass_union (S T : Finset ℕ) : mass (S ∪ T) ≤ mass S + mass T := by
  have hn := mass_mono (empty_subset (S ∩ T))
  have he : mass (S ∪ T) + mass (S ∩ T) = mass S + mass T := sum_union_inter
  have h₀ : mass ∅ = 0 := by simp [mass]
  linarith

variable (h : Profile a b c q r)
include h

theorem Profile.range (hp : p ∈ packet b c q r n) (hm : n ≤ m) (hm' : m ≤ n+n/200) :
    6*b*m < 8*c*p ∧ 8*c*p ≤ 7*b*m := by
  obtain ⟨_,hl,hu,_⟩ := h.mem hp
  have h₁ := Nat.mul_le_mul_left b (show 200*m ≤ 201*n by omega)
  have h₂ := Nat.mul_le_mul_left b hm
  constructor <;> linarith only [hl,hu,h₁,h₂,Nat.zero_le (b*n)]

theorem Profile.log_bound (hn : (b+1)^2 ≤ n) (hp : p ∈ packet b c q r n) :
    Real.log p ≤ 3/2 * Real.log n := by
  obtain ⟨hpr,_,hu,_⟩ := h.mem hp
  have hb : p ≤ (b+1)*n := by
    have := Nat.le_mul_of_pos_left p h.num
    linarith
  have h₁ : (b+1:ℝ)^2 ≤ n := by exact_mod_cast hn
  have h₂ : (p:ℝ) ≤ (b+1:ℝ)*n := by exact_mod_cast hb
  have h₃ := Real.log_le_log (by positivity : 0 < (b+1:ℝ)^2) h₁
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h₄ := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) h₂
  rw [Real.log_pow] at h₃
  rw [Real.log_mul (by positivity) (by positivity)] at h₄
  push_cast at h₃
  linarith

theorem Profile.total : ∀ᶠ n in atTop, 19/20 * width b c q * n < mass (packet b c q r n) := by
  filter_upwards [h.limit.eventually (lt_mem_nhds
    (show 19/20 * width b c q < width b c q by linarith [h.positive])),
    eventually_gt_atTop 0] with n ht hn
  exact (lt_div_iff₀ (by positivity : (0:ℝ) < n)).mp ht


theorem Profile.single : ∀ᶠ n : ℕ in atTop, ∀ p ∈ packet b c q r n,
    Real.log p ≤ 1/10 * width b c q * n := by
  have he : 0 < width b c q / 20 := by have := h.positive; positivity
  filter_upwards [eventually_ge_atTop ((b+1)^2),eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.bound he)]
      with n hn hn' hl p hp
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn'.le)
  rw [Real.norm_eq_abs,abs_of_nonneg hlog,id_eq,Real.norm_eq_abs,abs_of_nonneg
    (Nat.cast_nonneg n)] at hl
  linarith [h.log_bound hn hp]

theorem Profile.supply :
    ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, n ≤ K*(Nat.log 2 n+1)*(packet b c q r n).card := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2 / width b c q)
  have hK' := (div_lt_iff₀ h.positive).mp hK
  refine ⟨K,?_⟩
  filter_upwards [h.total,eventually_ge_atTop ((b+1)^2),eventually_gt_atTop 1]
    with n ht hn hn'
  let S := packet b c q r n
  have hu := mass_le S (fun p hp => h.log_bound hn hp)
  have hl : Real.log n ≤ (Nat.log 2 n+1:ℕ) := by
    have hlt : (n:ℝ) < 2^(Nat.log 2 n+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hlog := Real.log_le_log (by positivity) hlt.le
    rw [Real.log_pow] at hlog
    exact hlog.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have ht' : width b c q * n ≤ 2*((Nat.log 2 n+1:ℕ):ℝ) * S.card := by
    change 19/20 * width b c q * n < mass S at ht
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card),
      mul_nonneg (Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn'.le))
        (Nat.cast_nonneg S.card)]
  have hfin : (n:ℝ) ≤ K*((Nat.log 2 n+1:ℕ):ℝ)*S.card := by
    linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg K : (0:ℝ) ≤ K),
      mul_le_mul_of_nonneg_right hK'.le (Nat.cast_nonneg n)]
  exact_mod_cast hfin

theorem Profile.good (hloss : Loss a b c q r v) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ Icc n (n+n/200),
      ∃ E : Finset ℕ, E ⊆ packet b c q r n ∧
       mass E ≤ 1/5 * width b c q * n ∧ 4 * E.card ≤ (packet b c q r n).card ∧
       ∀ p ∈ packet b c q r n, ∀ j : ℕ, a+b*(j:ℤ) = (c:ℤ)*p → p ∉ E →
         GoodWeights m p j (v m) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hloss
  filter_upwards [h.total,eventually_ge_atTop ((b+1)^2),eventually_ge_atTop N,
    eventually_gt_atTop 1] with n ht hn hn' hn₁ m hm
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  obtain ⟨E,hE,hg⟩ := hN m (hn'.trans hm₁)
  let S := packet b c q r n
  let T := S ∩ E
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn₁)
  have hl' := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hm₁)
  have hcard : (T.card:ℝ) ≤ E.card := by exact_mod_cast card_le_card (inter_subset_right : T ⊆ E)
  have hmul : 8*Real.log n*T.card ≤ width b c q * m :=
    le_trans (mul_le_mul (by gcongr) hcard (by positivity) (by positivity)) hE
  have hmn : 200*(m:ℝ) ≤ 201*n := by exact_mod_cast (show 200*m ≤ 201*n by omega)
  have hw := mul_le_mul_of_nonneg_left hmn h.positive.le
  have hs : T ⊆ S := inter_subset_left
  have hE' : (T.card:ℝ)*(3/2 * Real.log n) ≤ 1/5 * width b c q * n := by
    linarith [mul_nonneg h.positive.le (Nat.cast_nonneg n)]
  refine ⟨T,hs,(mass_le T (fun p hp => h.log_bound hn (hs hp))).trans hE',?_,?_⟩
  · have hu := mass_le S (fun p hp => h.log_bound hn hp)
    change 19/20 * width b c q * n < mass S at ht
    have hcl : 4*(T.card:ℝ) ≤ S.card := by
      apply le_of_mul_le_mul_right _ hlog
      linarith [mul_nonneg h.positive.le (Nat.cast_nonneg n)]
    exact_mod_cast hcl
  · intro p hp j he hne
    obtain ⟨h₁,h₂⟩ := h.range hp hm₁ hm₂
    exact hg p j (h.mem hp).1 h₁ h₂ (h.mem hp).2.2.2 he
      (fun he' => hne (mem_inter.mpr ⟨hp,he'⟩))

end TaylorGalois.Slice
