import TaylorGalois.CountFieldCorr

/-!
# Amplification on products of three primes

The image of the ordered triples from a set of primes has cardinality at
least one sixth of the cube of its cardinality. Repeated primes are allowed.
This lets us use elementary correlation estimates of size quadratic in the
parameter, while the amplified sum runs over a cubic interval.
-/

namespace TaylorGalois.Sieve
open Finset

private theorem eq_pair {p q r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (h : p*q = r*s) : p = r ∧ q = s ∨ p = s ∧ q = r := by
  have h' : p ∣ r*s := h ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp h' with h₁|h₁
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h₁
    exact .inl ⟨rfl, Nat.mul_left_cancel hp.pos h⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hs).mp h₁
    rw [mul_comm r] at h
    exact .inr ⟨rfl, Nat.mul_left_cancel hp.pos h⟩

private def prod3 (t : ℕ × ℕ × ℕ) := t.1 * (t.2.1 * t.2.2)

private def orders (p q r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {(p,q,r), (p,r,q), (q,p,r), (q,r,p), (r,p,q), (r,q,p)}

private theorem card_orders (p q r : ℕ) : (orders p q r).card ≤ 6 := by
  unfold orders
  iterate 5
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  exact (card_singleton _).le

private theorem in_orders {a b c p q r : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : a*(b*c) = p*(q*r)) : (a,b,c) ∈ orders p q r := by
  have h' : a ∣ p*(q*r) := h ▸ dvd_mul_right a (b*c)
  rw [ha.dvd_mul, ha.dvd_mul, Nat.prime_dvd_prime_iff_eq ha hp,
      Nat.prime_dvd_prime_iff_eq ha hq, Nat.prime_dvd_prime_iff_eq ha hr] at h'
  rcases h' with rfl|rfl|rfl
  · rcases eq_pair hb hq hr (Nat.mul_left_cancel ha.pos h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [orders]
  · rw [mul_left_comm p] at h
    rcases eq_pair hb hp hr (Nat.mul_left_cancel ha.pos h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [orders]
  · rw [mul_comm q, mul_left_comm p] at h
    rcases eq_pair hb hp hq (Nat.mul_left_cancel ha.pos h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [orders]

/-- The distinct three-prime products used for amplification. -/
def triples (P : Finset ℕ) := (P ×ˢ (P ×ˢ P)).image prod3

private theorem card_triple_fiber {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : x ∈ triples P) :
    ((P ×ˢ (P ×ˢ P)).filter (fun t => prod3 t = x)).card ≤ 6 := by
  obtain ⟨⟨p,q,r⟩,h,rfl⟩ := mem_image.mp hx
  simp only [mem_product] at h
  refine le_trans (card_le_card ?_) (card_orders p q r)
  rintro ⟨a,b,c⟩ ht
  simp only [mem_filter, mem_product] at ht
  exact in_orders (hp _ ht.1.1) (hp _ ht.1.2.1) (hp _ h.1) (hp _ h.2.1) (hp _ h.2.2) ht.2

theorem card_triples {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    P.card ^ 3 ≤ 6 * (triples P).card := by
  let U := P ×ˢ (P ×ˢ P)
  have hm : Set.MapsTo prod3 ↑U ↑(triples P) := fun t ht => mem_image_of_mem _ ht
  calc
    _ = U.card := by simp [U, pow_succ, mul_assoc]
    _ = _ := card_eq_sum_card_fiberwise hm
    _ ≤ ∑ _ ∈ triples P, 6 := by
      exact sum_le_sum fun _ hx => card_triple_fiber hp hx
    _ = _ := by simp [mul_comm]

/-- Every product occurs at most six times in the ordered sum, even
when one or more of the primes are repeated. -/
theorem sum_ordered_triples_le {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    (w : ℕ → ℤ) (hw : ∀ x, 0 ≤ w x) :
    (∑ p ∈ P, ∑ q ∈ P, ∑ r ∈ P, w (p*(q*r))) ≤ 6 * ∑ x ∈ triples P, w x := by
  let U := P ×ˢ (P ×ˢ P)
  have hm : ∀ t ∈ U, prod3 t ∈ triples P := fun _ ht => mem_image_of_mem _ ht
  calc
    _ = ∑ t ∈ U, w (prod3 t) := by simp only [U, sum_product, prod3]
    _ = ∑ x ∈ triples P, ∑ _ ∈ U.filter (fun t => prod3 t = x), w x :=
      (sum_fiberwise_of_maps_to' hm w).symm
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_triple_fiber hp hx) (hw x)

theorem triples_subset {P : Finset ℕ} {H : ℕ} (hp : ∀ p ∈ P, p < H) :
    triples P ⊆ range (H^3) := by
  intro x hx
  obtain ⟨⟨p,q,r⟩,h,rfl⟩ := mem_image.mp hx
  simp only [mem_product] at h
  rw [mem_range, show H^3 = H*(H*H) by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt (hp _ h.1)
    (Nat.mul_lt_mul_of_lt_of_lt (hp _ h.2.1) (hp _ h.2.2))

theorem chi_triples {P : Finset ℕ} {d : ℤ} (h : ∀ p ∈ P, chi d p = 1)
    {x : ℕ} (hx : x ∈ triples P) : chi d x = 1 := by
  obtain ⟨⟨p,q,r⟩,ht,rfl⟩ := mem_image.mp hx
  simp only [mem_product] at ht
  simp [prod3, chi_mul, h _ ht.1, h _ ht.2.1, h _ ht.2.2]

end TaylorGalois.Sieve
