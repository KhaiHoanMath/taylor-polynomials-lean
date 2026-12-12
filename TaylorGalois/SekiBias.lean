import TaylorGalois.WindowWeights

/-!
# Factorial quotients comparing two nonzero residues modulo five

The ratio of the two products is bounded between 1/(N+1) and N+1
by interlacing. Its valuation at a prime p other than five is
computed recursively. Once we strip one power of p from every
multiple, the two residue classes have both been multiplied by
the inverse of p modulo five.
-/

namespace TaylorGalois.Primes.Five
open Nat Finset Bias

def Good (r : ℕ) : Prop := 0 < r ∧ r < 5

instance (r : ℕ) : Decidable (Good r) := by unfold Good; infer_instance

def rot (r i : ℕ) := r*i%5

def recip (p : ℕ) := (p%5)^3%5

def step (i N : ℕ) : ℤ := if i ≤ N%5 then 1 else 0

def pulse (r a b t : ℕ) : ℤ := step (rot r a) t - step (rot r b) t

def sign (r a b t : ℕ) : ℤ :=
  (if t%5 = rot r a then 1 else 0) - (if t%5 = rot r b then 1 else 0)

def edge (r a b N : ℕ) : Ratio :=
  ⟨side 5 (rot r a) N, side 5 (rot r b) N, side_pos .., side_pos ..⟩

variable {r a b i j p : ℕ}

theorem Good.rot (hr : Good r) (ha : Good a) : Good (rot r a) := by
  have hv : ∀ i j : Fin 5, Good i → Good j → Good (Five.rot i j) := by decide +kernel
  exact hv ⟨r,hr.2⟩ ⟨a,ha.2⟩ hr ha

theorem recip_good (hp : p.Prime) (h5 : p ≠ 5) : Good (recip p) := by
  have hn : ¬5 ∣ p := fun h ↦ h5 ((Nat.prime_dvd_prime_iff_eq
    (by decide : Nat.Prime 5) hp).mp h).symm
  have he : ∀ i : Fin 5, i.val ≠ 0 → Good (i.val^3%5) := by decide +kernel
  exact he ⟨p%5, by omega⟩ (by simp [Nat.dvd_iff_mod_eq_zero] at hn; exact hn)

private theorem step_succ (hi : Good i) (N : ℕ) :
    step i (N+1) = step i N + (if (N+1)%5 = i then 1 else 0)
      - (if (N+1)%5 = 0 then 1 else 0) := by
  unfold Good at hi
  unfold step
  split_ifs <;> omega

theorem pulse_succ (hr : Good r) (ha : Good a) (hb : Good b) (N : ℕ) :
    pulse r a b (N+1) = pulse r a b N + sign r a b (N+1) := by
  unfold pulse sign
  rw [step_succ (hr.rot ha),step_succ (hr.rot hb)]
  ring

private theorem interlace (hi : Good i) (hj : Good j) (hij : i < j) (N : ℕ) :
    (i ≤ N%5 ∧ N%5 < j → side 5 j N ≤ side 5 i N ∧ side 5 i N ≤ side 5 j N * (N+1)) ∧
    (¬ (i ≤ N%5 ∧ N%5 < j) → side 5 i N ≤ side 5 j N ∧ side 5 j N ≤ side 5 i N * (N+1)) := by
  unfold Good at hi hj
  induction N with
  | zero => simp [side]
  | succ N ih =>
    rw [next_side,next_side]
    by_cases h1 : (N+1)%5 = i
    · rw [if_pos h1, if_neg (show (N+1)%5 ≠ j by omega), mul_one]
      have hh := ih.2 (by omega)
      exact ⟨fun _ ↦ ⟨hh.2,Nat.mul_le_mul hh.1 (by omega)⟩, fun _ ↦ by omega⟩
    rw [if_neg h1,mul_one]
    by_cases h2 : (N+1)%5 = j
    · rw [if_pos h2]
      have hh := ih.1 (by omega)
      exact ⟨fun _ ↦ by omega,fun _ ↦ ⟨hh.2,Nat.mul_le_mul hh.1 (by omega)⟩⟩
    rw [if_neg h2,mul_one]
    exact ⟨fun h ↦ ⟨(ih.1 (by omega)).1, (ih.1 (by omega)).2.trans
      (Nat.mul_le_mul_left _ (by omega))⟩, fun h ↦ ⟨(ih.2 (by omega)).1,
      (ih.2 (by omega)).2.trans (Nat.mul_le_mul_left _ (by omega))⟩⟩

private theorem side_le (hi : Good i) (hj : Good j) (N : ℕ) :
    side 5 i N ≤ side 5 j N * (N+1) := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := interlace hi hj h N
    by_cases hc : i ≤ N%5 ∧ N%5 < j
    · exact (hh.1 hc).2
    · exact (hh.2 hc).1.trans (Nat.le_mul_of_pos_right _ (by omega))
  · subst j; exact Nat.le_mul_of_pos_right _ (by omega)
  · have hh := interlace hj hi h N
    by_cases hc : j ≤ N%5 ∧ N%5 < i
    · exact (hh.1 hc).1.trans (Nat.le_mul_of_pos_right _ (by omega))
    · exact (hh.2 hc).2

theorem edge_close (hr : Good r) (ha : Good a) (hb : Good b) (N : ℕ) :
    (edge r a b N).Close (N+1) :=
  ⟨side_le (hr.rot ha) (hr.rot hb) _, side_le (hr.rot hb) (hr.rot ha) _⟩

private theorem sign_mul (hp : p.Prime) (h5 : p ≠ 5) (hr : Good r) (ha : Good a)
    (hb : Good b) (t : ℕ) :
    sign r a b (p*t) = sign (rot (recip p) r) a b t := by
  have he : ∀ i j k x : Fin 5, i.val ≠ 0 →
      (i.val*x.val%5 = rot j k ↔ x.val = rot (rot (i.val^3%5) j) k) := by decide +kernel
  have hn : ¬5 ∣ p := fun h ↦ h5 ((Nat.prime_dvd_prime_iff_eq
    (by decide : Nat.Prime 5) hp).mp h).symm
  have hp0 : p%5 ≠ 0 := fun h ↦ hn (Nat.dvd_of_mod_eq_zero h)
  unfold sign recip
  rw [Nat.mul_mod]
  simp only [he ⟨p%5,by omega⟩ ⟨r,hr.2⟩ ⟨a,ha.2⟩ ⟨t%5,by omega⟩ hp0,
    he ⟨p%5,by omega⟩ ⟨r,hr.2⟩ ⟨b,hb.2⟩ ⟨t%5,by omega⟩ hp0]

theorem edge_succ (r a b p N : ℕ) :
    Ratio.v p (edge r a b (N+1)) = Ratio.v p (edge r a b N)
      + sign r a b (N+1) * (N+1).factorization p := by
  unfold Ratio.v edge sign
  simp only [next_side]
  split_ifs <;> simp only [mul_one, factorization_mul (side_pos ..).ne'
    (Nat.succ_ne_zero _), Finsupp.add_apply, Int.natCast_add] <;> ring

theorem edge_recurse (hp : p.Prime) (h5 : p ≠ 5) (hr : Good r) (ha : Good a)
    (hb : Good b) (N : ℕ) :
    Ratio.v p (edge r a b N) = pulse (rot (recip p) r) a b (N/p) +
      Ratio.v p (edge (rot (recip p) r) a b (N/p)) := by
  have hg := (recip_good hp h5).rot hr
  induction N with
  | zero =>
    have h₁ := (hg.rot ha).1
    have h₂ := (hg.rot hb).1
    simp [Ratio.v,edge,side,pulse,step,h₁.ne',h₂.ne']
  | succ N ih =>
    rw [edge_succ,ih,Nat.succ_div]
    by_cases hd : p ∣ N+1
    · rw [if_pos hd,pulse_succ hg ha hb,edge_succ]
      have he : p * (N/p+1) = N+1 := by
        have h := Nat.mul_div_cancel' hd
        rwa [Nat.succ_div, if_pos hd] at h
      have hχ : sign r a b (N+1) = sign (rot (recip p) r) a b (N/p+1) := by
        conv_lhs => rw [← he]
        exact sign_mul hp h5 hr ha hb _
      have hv : (N+1).factorization p = 1 + (N/p+1).factorization p := by
        rw [← he, factorization_mul hp.ne_zero (Nat.succ_ne_zero _), Finsupp.add_apply,
          hp.factorization_self]
      rw [hχ,hv]
      push_cast
      ring
    · rw [if_neg hd, factorization_eq_zero_of_not_dvd hd]
      simp

theorem edge_zero (_hp : p.Prime) {N : ℕ} (h : N < p) (r a b : ℕ) :
    Ratio.v p (edge r a b N) = 0 := by
  induction N with
  | zero => simp [Ratio.v,edge,side]
  | succ N ih =>
    rw [edge_succ,ih (by omega), factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt (by omega) h)]
    simp

theorem edge_bound (hp : p.Prime) (hr : Good r) (ha : Good a) (hb : Good b) (N : ℕ) :
    -(Nat.log p N : ℤ) ≤ Ratio.v p (edge r a b N) := by
  by_cases h5 : p = 5
  · subst p
    suffices hn : Ratio.v 5 (edge r a b N) = 0 by omega
    induction N with
    | zero => simp [Ratio.v,edge,side]
    | succ N ih =>
      rw [edge_succ,ih]
      by_cases hd : 5 ∣ N+1
      · have h₁ := (hr.rot ha).1
        have h₂ := (hr.rot hb).1
        simp [sign, Nat.mod_eq_zero_of_dvd hd, h₁.ne,h₂.ne]
      rw [factorization_eq_zero_of_not_dvd hd]
      simp
  induction N using Nat.strong_induction_on generalizing r with
  | h N ih =>
    by_cases h : N < p
    · rw [edge_zero hp h]; omega
    have hg := (recip_good hp h5).rot hr
    have hv := ih (N/p) (Nat.div_lt_self (hp.pos.trans_le (by omega)) hp.one_lt) hg
    rw [Nat.log_div_base] at hv
    have := Nat.log_pos hp.one_lt (show p ≤ N by omega)
    rw [edge_recurse hp h5 hr ha hb]
    unfold pulse step
    split_ifs <;> omega

theorem edge_single (hp : p.Prime) (h5 : p ≠ 5) (hr : Good r) (ha : Good a) (hb : Good b)
    {N : ℕ} (hs : N < p^2) :
    Ratio.v p (edge r a b N) = pulse (rot (recip p) r) a b (N/p) := by
  rw [edge_recurse hp h5 hr ha hb, edge_zero hp
    ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← sq])), add_zero]

end TaylorGalois.Primes.Five

