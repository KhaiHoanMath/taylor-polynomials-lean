import TaylorGalois.AutomaticRecurrentEndpoint
import TaylorGalois.AutomaticPeriodicLimit

/-!
# Power limits from self-loops in recurrent classes

A Jensen-square identity shows that a finite-period vector is fixed by a
stochastic matrix whenever all recurrent states have positive self-loops.
The transient-state criterion then extends the equality to every state.
The existing periodic power limit and sup-norm contraction yield a limit
of the full sequence of powers.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def squareGap (P : Matrix σ σ ℝ) (h : σ → ℝ) (i : σ) : ℝ :=
  ∑ j, P i j * (h j - (P *ᵥ h) i) ^ 2

theorem squareGap_nonneg {P : Matrix σ σ ℝ} (hP : Stochastic P)
    (h : σ → ℝ) (i : σ) : 0 ≤ squareGap P h i :=
  sum_nonneg fun j _ => mul_nonneg (hP.1 i j) (sq_nonneg _)

theorem squareGap_eq {P : Matrix σ σ ℝ} (hP : Stochastic P)
    (h : σ → ℝ) (i : σ) :
    squareGap P h i = (P *ᵥ (fun j => h j ^ 2)) i - ((P *ᵥ h) i) ^ 2 := by
  let m := (P *ᵥ h) i
  calc
    squareGap P h i = (∑ j, P i j * h j ^ 2) -
        (2*m) * (∑ j, P i j * h j) + m^2 * (∑ j, P i j) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      change P i j * (h j - m)^2 = _
      ring
    _ = (P *ᵥ (fun j => h j ^ 2)) i - ((P *ᵥ h) i) ^ 2 := by
      rw [hP.2 i]
      change (P *ᵥ (fun j => h j ^ 2)) i - (2*m)*m + m^2*1 = _
      change _ = (P *ᵥ (fun j => h j ^ 2)) i - m^2
      ring

/-- A periodic vector is fixed at each recurrent state with a self-loop. -/
theorem periodic_vector_fixed_at_recurrent {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {d : ℕ} (hd : 0 < d) {h : σ → ℝ} (hh : P ^ d *ᵥ h = h)
    {i : σ} (hi : Recurrent P i) (hloop : 0 < P i i) : (P *ᵥ h) i = h i := by
  let z : ℕ → σ → ℝ := fun k => P ^ k *ᵥ h
  let u : σ → ℝ := fun j => ∑ k ∈ range d, (z k j)^2
  have hz (k : ℕ) : P *ᵥ z k = z (k+1) := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hshift (j : σ) : (∑ k ∈ range d, (z (k+1) j)^2) =
      ∑ k ∈ range d, (z k j)^2 := by
    have he := sum_range_succ' (fun k => (z k j)^2) d
    rw [sum_range_succ] at he
    have hper : z d j = z 0 j := by simp [z, hh]
    rw [hper] at he
    exact (add_right_cancel he).symm
  have hsum (j : σ) : (∑ k ∈ range d, squareGap P (z k) j) = (P *ᵥ u) j - u j := by
    calc
      _ = ∑ k ∈ range d, ((P *ᵥ (fun a => (z k a)^2)) j - (z (k+1) j)^2) := by
        apply sum_congr rfl
        intro k _
        rw [squareGap_eq hP, hz]
      _ = (P *ᵥ u) j - u j := by
        rw [sum_sub_distrib, hshift]
        congr 1
        simp only [u, Matrix.mulVec, dotProduct, mul_sum]
        rw [sum_comm]
  have hv (j : σ) : 0 ≤ (P *ᵥ u) j - u j := by
    rw [← hsum]
    exact sum_nonneg fun k _ => squareGap_nonneg hP _ _
  have hbound : (1-P) *ᵥ (-u) = P *ᵥ u - u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
    abel
  have hzero := nonnegative_coboundary_zero_on_recurrent hP hv hbound hi
  change (P *ᵥ u) i - u i = 0 at hzero
  rw [← hsum] at hzero
  have hg0 := (sum_eq_zero_iff_of_nonneg
    (fun k _ => squareGap_nonneg hP (z k) i)).mp hzero 0 (mem_range.mpr hd)
  have hg : squareGap P h i = 0 := by simpa [z] using hg0
  have hterm := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hP.1 i j) (sq_nonneg (h j - (P *ᵥ h) i)))).mp hg i (mem_univ i)
  have hs : (h i - (P *ᵥ h) i)^2 = 0 := (mul_eq_zero.mp hterm).resolve_left hloop.ne'
  nlinarith [sq_nonneg (h i - (P *ᵥ h) i)]

theorem abs_pow_mulVec_le {P : Matrix σ σ ℝ} (hP : Stochastic P)
    (v : σ → ℝ) (n : ℕ) (i : σ) :
    |(P ^ n *ᵥ v) i| ≤ (P ^ n *ᵥ (fun j => |v j|)) i := by
  calc
    |(P ^ n *ᵥ v) i| ≤ ∑ j, |(P ^ n) i j * v j| := abs_sum_le_sum_abs _ _
    _ = _ := by simp only [abs_mul, abs_of_nonneg ((hP.pow n).1 i _), Matrix.mulVec, dotProduct]

/-- With self-loops in every recurrent class, a finite-period vector has
period one. Transient coordinates are handled by their proved decay. -/
theorem periodic_vector_fixed {P : Matrix σ σ ℝ} (hP : Stochastic P)
    (hloop : ∀ i, Recurrent P i → 0 < P i i)
    {d : ℕ} (hd : 0 < d) {h : σ → ℝ} (hh : P ^ d *ᵥ h = h) : P *ᵥ h = h := by
  let w : σ → ℝ := P *ᵥ h - h
  have hwr (i : σ) (hi : Recurrent P i) : w i = 0 := by
    change (P *ᵥ h) i - h i = 0
    rw [periodic_vector_fixed_at_recurrent hP hd hh hi (hloop i hi), sub_self]
  have hlim := (tendsto_zero_iff_zero_on_recurrent hP
    (fun i => abs_nonneg (w i))).mpr (fun i hi => by simp [hwr i hi])
  have hwper : P ^ d *ᵥ w = w := by
    dsimp [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ, pow_succ',
      ← Matrix.mulVec_mulVec, hh]
  have hwconst (n : ℕ) : P ^ (d*n) *ᵥ w = w := by
    rw [pow_mul]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hwper]
  have hcofinal : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_id.const_mul_atTop' hd
  have hwzero (i : σ) : w i = 0 := by
    have hlim' := (hlim i).comp hcofinal
    have hb (n : ℕ) : |w i| ≤ (P ^ (d*n) *ᵥ (fun j => |w j|)) i := by
      have hb := abs_pow_mulVec_le hP w (d*n) i
      rw [hwconst] at hb
      exact hb
    have hz : |w i| ≤ 0 := ge_of_tendsto hlim' (Eventually.of_forall hb)
    exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
  ext i
  exact sub_eq_zero.mp (hwzero i)

/-- A convergent positive-power subsequence converges on the full sequence
once its limiting columns are fixed by the original stochastic matrix. -/
theorem powerLimit_of_power_subsequence {P L : Matrix σ σ ℝ}
    (hP : Stochastic P) {d : ℕ} (hd : 0 < d)
    (hL : PowerLimit (P ^ d) L) (hfix : P * L = L) : PowerLimit P L := by
  intro i j
  let e : ℕ → σ → ℝ := fun n a => (P ^ n) a j - L a j
  have he (n : ℕ) : P *ᵥ e n = e (n+1) := by
    ext a
    change (P *ᵥ ((fun b => (P ^ n) b j) - (fun b => L b j))) a = _
    rw [Matrix.mulVec_sub]
    change (P * P ^ n) a j - (P * L) a j = _
    rw [← pow_succ', hfix]
  have hanti : Antitone (fun n => ‖e n‖) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [← he]
    exact hP.norm_mulVec_le _
  have hsub : Tendsto (fun n => ‖e (d*n)‖) atTop (𝓝 0) := by
    have hv : Tendsto (fun n => e (d*n)) atTop (𝓝 (0 : σ → ℝ)) := by
      apply tendsto_pi_nhds.mpr
      intro a
      have ht := (hL a j).sub (tendsto_const_nhds (x := L a j))
      simpa only [e, pow_mul, sub_self, Pi.zero_apply] using ht
    simpa only [norm_zero] using hv.norm
  have hcofinal : Tendsto (fun n : ℕ => d*n) atTop atTop :=
    tendsto_id.const_mul_atTop' hd
  have hall : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) :=
    (tendsto_iff_tendsto_subseq_of_antitone hanti hcofinal).mpr hsub
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hall.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (show |(P ^ n) i j - L i j| ≤ ‖e n‖ from
    by simpa only [e, Real.norm_eq_abs] using norm_le_pi_norm (e n) i).trans_lt hn

/-- Every finite stochastic matrix whose recurrent states have self-loops
has a limit of its full power sequence. -/
theorem exists_powerLimit_of_recurrent_diagonal {P : Matrix σ σ ℝ}
    (hP : Stochastic P) (hloop : ∀ i, Recurrent P i → 0 < P i i) :
    ∃ L : Matrix σ σ ℝ, PowerLimit P L := by
  obtain ⟨d, hd, L, hL⟩ := exists_periodic_power_limit hP
  have hfix : P * L = L := by
    ext i j
    have hper : P ^ d *ᵥ (fun a => L a j) = (fun a => L a j) := by
      ext a
      exact congrFun (congrFun hL.left_fixed a) j
    exact congrFun (periodic_vector_fixed hP hloop hd hper) i
  exact ⟨L, powerLimit_of_power_subsequence hP hd hL hfix⟩

end TaylorGalois.Automatic
