import TaylorGalois.SekiBias

/-!
# Products of factorial quotients modulo five

A list of quadruples prescribes powers of ratios. Each entry
`(k,j,a,b)` compares residues ra and rb at height N/j with
multiplicity k. The signed weight at a large prime is a function
only of the residue r/p modulo five and the quotient N/p.
-/

namespace TaylorGalois.Primes.Five
open Nat Bias

abbrev Item := ℕ × ℕ × ℕ × ℕ
abbrev Valid (L : List Item) := ∀ x ∈ L, Good x.2.2.1 ∧ Good x.2.2.2

def size : List Item → ℕ
  | [] => 0
  | (k,_,_,_) :: l => k + size l

def power (x : Ratio) (k : ℕ) : Ratio :=
  ⟨x.a^k, x.b^k, pow_pos x.ha _, pow_pos x.hb _⟩

def mix (r N : ℕ) : List Item → Ratio
  | [] => ⟨1,1,by decide,by decide⟩
  | (k,j,a,b)::l => (power (edge r a b (N/j)) k).prod (mix r N l)

def score (r t : ℕ) : List Item → ℤ
  | [] => 0
  | (k,j,a,b)::l => k * pulse r a b (t/j) + score r t l

def penalty (r : ℕ) : List Item → ℕ
  | [] => 0
  | (k,_,a,b)::l => (if rot r b < rot r a then k else 0) + penalty r l

private theorem v_power (p : ℕ) (x : Ratio) (k : ℕ) :
    Ratio.v p (power x k) = k * Ratio.v p x := by
  simp [Ratio.v, power, factorization_pow, mul_sub]

private theorem close_power {x : Ratio} {N : ℕ} (hx : x.Close N) (k : ℕ) :
    (power x k).Close (N^k) := by
  unfold power
  constructor
  · simpa only [mul_pow] using Nat.pow_le_pow_left hx.1 k
  · simpa only [mul_pow] using Nat.pow_le_pow_left hx.2 k

variable {r p : ℕ} {L : List Item}

theorem mix_close (hr : Good r) (hl : Valid L) (N : ℕ) : (mix r N L).Close ((N+1)^size L) := by
  induction L with
  | nil => simp [mix,size,Ratio.Close]
  | cons x l ih =>
    obtain ⟨k,j,a,b⟩ := x
    obtain ⟨⟨ha,hb⟩,ht⟩ := List.forall_mem_cons.mp hl
    have he := edge_close hr ha hb (N/j)
    have hle : N/j+1 ≤ N+1 := Nat.succ_le_succ (Nat.div_le_self N j)
    have he' : (edge r a b (N/j)).Close (N+1) :=
      ⟨he.1.trans (Nat.mul_le_mul_left _ hle), he.2.trans (Nat.mul_le_mul_left _ hle)⟩
    rw [mix,size,pow_add]
    exact (close_power he' k).prod (ih ht)

theorem mix_bound (hp : p.Prime) (hr : Good r) (hl : Valid L) (N : ℕ) :
    -((size L : ℤ) * log p N) ≤ Ratio.v p (mix r N L) := by
  induction L with
  | nil => simp [mix,size,Ratio.v]
  | cons x l ih =>
    obtain ⟨k,j,a,b⟩ := x
    obtain ⟨⟨ha,hb⟩,ht⟩ := List.forall_mem_cons.mp hl
    have he := edge_bound (a := a) (b := b) hp hr ha hb (N/j)
    have hm := Nat.log_mono_right (b := p) (Nat.div_le_self N j)
    have he' : -(Nat.log p N : ℤ) ≤ Ratio.v p (edge r a b (N/j)) := by omega
    rw [mix,size,Ratio.v_prod,v_power,Nat.cast_add,add_mul,neg_add,← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left he' (by positivity)) (ih ht)

theorem mix_large (hp : p.Prime) (h5 : p ≠ 5) (hr : Good r) (hl : Valid L)
    {N : ℕ} (hs : N < p^2) :
    Ratio.v p (mix r N L) = score (rot (recip p) r) (N/p) L := by
  induction L with
  | nil => simp [mix,score,Ratio.v]
  | cons x l ih =>
    obtain ⟨k,j,a,b⟩ := x
    obtain ⟨⟨ha,hb⟩,ht⟩ := List.forall_mem_cons.mp hl
    rw [mix,score,Ratio.v_prod,v_power,ih ht,
      edge_single hp h5 hr ha hb ((Nat.div_le_self N j).trans_lt hs),swap_div N p j]

theorem score_lb (r t : ℕ) (L : List Item) : -(penalty r L : ℤ) ≤ score r t L := by
  induction L with
  | nil => simp [score,penalty]
  | cons x l ih =>
    obtain ⟨k,j,a,b⟩ := x
    rw [score,penalty,Nat.cast_add,neg_add]
    apply add_le_add _ ih
    unfold pulse step
    split_ifs <;> simp
    omega

theorem rot_one_iff {p r : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (hr : Good r) :
    rot (recip p) r = 1 ↔ p%5 = r := by
  have he : ∀ i j : Fin 5, i.val ≠ 0 → (rot (i.val^3%5) j = 1 ↔ i.val = j.val) := by
    decide +kernel
  have hn : ¬5 ∣ p := fun h ↦ h5 ((Nat.prime_dvd_prime_iff_eq
    (by decide : Nat.Prime 5) hp).mp h).symm
  exact he ⟨p%5,by omega⟩ ⟨r,hr.2⟩ (fun h ↦ hn (Nat.dvd_of_mod_eq_zero h))

end TaylorGalois.Primes.Five

