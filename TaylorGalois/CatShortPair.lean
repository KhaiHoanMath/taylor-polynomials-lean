import TaylorGalois.CatTraceProduct
import TaylorGalois.Primes

/-!
# The shifted product for two Catalan blocks

At a prime in the Catalan window the vanishing labels form one
inertia orbit. The other block is consequently a Frobenius-stable
set of units. Its trace is twice its size in the residue field.
-/

open Finset Equiv MulAction
open scoped Pointwise Classical
noncomputable section
namespace TaylorGalois.Catalan.Pair
open TraceProduct (trace trace_action)

variable {α G R : Type*} [Fintype α] [Group G] [MulAction G α] [CommRing R]
    {n : ℕ} {B : Set α}

/-- Every translate is one of the two blocks. -/
theorem pair (hB : IsBlock G B) (hh : 2 * B.ncard = Nat.card α) (g : G) :
    g • B = B ∨ g • B = Bᶜ := by
  rcases hB.smul_eq_or_disjoint g with h|h
  · exact Or.inl h
  right
  refine Set.eq_of_subset_of_ncard_le (fun _ hi hi' => Set.disjoint_left.mp h hi hi') ?_
  rw [Set.ncard_smul_set]
  have := Set.ncard_add_ncard_compl B
  omega

theorem preserves_of_mem_iff (hB : IsBlock G B) (hh : 2 * B.ncard = Nat.card α)
    (g : G) (x : α) (hx : x ∈ B ↔ g • x ∈ B) : g • B = B := by
  refine (pair hB hh g).resolve_right fun he => ?_
  have h : x ∈ B ↔ g • x ∈ Bᶜ := by rw [← he, Set.smul_mem_smul_set_iff]
  exact iff_not_self (hx.symm.trans h)

/-- The shifted product D for two complementary blocks. -/
def shifted (n : ℕ) (u : α → R) (B : Set α) :=
  (n - trace u B) * (n - trace u Bᶜ)

theorem trace_add (u : α → R) (B : Set α) :
    trace u B + trace u Bᶜ = ∑ i, u i := by
  unfold trace
  rw [← Finset.sum_union]
  · congr 1
    ext i
    simp
  · simp only [Finset.disjoint_left,Set.mem_toFinset]
    exact fun _ hi hi' => hi' hi

theorem shifted_eq {u : α → R} (hu : ∑ i, u i = -1) (B : Set α) (n : ℕ) :
    shifted n u B = trace u B * trace u Bᶜ + n*(n+1) := by
  unfold shifted
  linear_combination -(n:R) * ((trace_add u B).trans hu)

theorem invariant {u : α → R} (hB : IsBlock G B) (hh : 2 * B.ncard = Nat.card α)
    {σ : R →+* R} {g : G} (hσ : ∀ i, σ (u i) = u (g • i)) :
    σ (shifted n u B) = shifted n u B := by
  rw [shifted,map_mul,map_sub,map_sub,map_natCast,trace_action hσ,trace_action hσ,
    Set.smul_set_compl]
  rcases pair hB hh g with he|he
  · rw [he]
  · rw [he,compl_compl,mul_comm]


/-- Transitivity excludes a zero shifted product. -/
theorem ne_zero [IsPretransitive G α] [CharZero R] [IsDomain R]
    (hB : IsBlock G B) (hh : 2 * B.ncard = Nat.card α)
    (hne : B.Nonempty) (hsmall : Bᶜ.Nonempty) {u : α → R} (hu : ∑ i, u i = -1)
    (ha : ∀ g : G, ∃ σ : R →+* R, ∀ i, σ (u i) = u (g • i)) :
    shifted n u B ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := hsmall
  obtain ⟨g,hg⟩ := exists_smul_eq G x y
  have he : g • B = Bᶜ := (pair hB hh g).resolve_left fun h =>
    hy (show y ∈ B by rw [← hg,← h]; exact Set.smul_mem_smul_set hx)
  obtain ⟨σ,hσ⟩ := ha g
  have ht : trace u B = n ↔ trace u Bᶜ = n := by
    have h₁ := trace_action hσ B
    have h₂ := trace_action hσ Bᶜ
    rw [he] at h₁
    rw [Set.smul_set_compl,he,compl_compl] at h₂
    exact ⟨fun h => by rw [← h₁,h,map_natCast],fun h => by rw [← h₂,h,map_natCast]⟩
  intro h
  have h₁ : trace u B = n := by
    rw [shifted,mul_eq_zero,sub_eq_zero,sub_eq_zero] at h
    exact h.elim Eq.symm (fun h' => ht.mpr h'.symm)
  have h₂ := ht.mp h₁
  have hz := (trace_add u B).trans hu
  rw [h₁,h₂] at hz
  have hne : ((n+n+1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact hne (by push_cast; rw [hz,neg_add_cancel])

private theorem bound_factor {u : α → R} (φ : R →+* ℂ) (hn : 1 ≤ n)
    (hm : 2 * B.ncard = n) (hu : ∀ i, ‖φ (u i)‖ < 4) :
    ‖φ (n - trace u B)‖ < 3 * (n:ℝ) := by
  have hcard : 2 * B.toFinset.card = n := by rwa [← Set.ncard_eq_toFinset_card']
  have hne : B.toFinset.Nonempty := card_pos.mp (by omega)
  rw [map_sub,map_natCast,trace,map_sum]
  refine lt_of_le_of_lt (norm_sub_le _ _) ?_
  rw [Complex.norm_natCast]
  have hb : ‖∑ i ∈ B.toFinset, φ (u i)‖ < (B.toFinset.card:ℝ) * 4 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact lt_of_le_of_lt (norm_sum_le _ _) (sum_lt_sum_of_nonempty hne fun i _ => hu i)
  have hc : 2 * (B.toFinset.card:ℝ) = n := by exact_mod_cast hcard
  linarith

theorem bound (φ : R →+* ℂ) (hn : 1 ≤ n) (hc : Nat.card α = n)
    (hh : 2 * B.ncard = n) {u : α → R} (hu : ∀ i, ‖φ (u i)‖ < 4)
    {D : ℤ} (hD : (D : R) = shifted n u B) : D.natAbs < 9 * n^2 := by
  have he : 2 * Bᶜ.ncard = n := by have := Set.ncard_add_ncard_compl B; omega
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_natAbs,Int.cast_abs,← Complex.norm_intCast,
    ← map_intCast φ,hD,shifted,map_mul,norm_mul]
  have h := mul_lt_mul'' (bound_factor φ hn hh hu) (bound_factor φ hn he hu)
    (norm_nonneg _) (norm_nonneg _)
  push_cast
  linarith


/-- Three primes in the full interval already suffice. -/
theorem force_zero (hn : 24 ≤ n) {D : ℤ} (hD : D.natAbs < 9 * n^2)
    (hd : ∀ p : ℕ, p.Prime → n+1 < p → p ≤ 2*n → p ∣ D.natAbs) : D = 0 := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂,h₃,h₄⟩ := Primes.three hn
  have hpq := (Nat.coprime_primes hp hq).mpr h₂.ne
  have hpr := (Nat.coprime_primes hp hr).mpr (h₂.trans h₃).ne
  have hqr := (Nat.coprime_primes hq hr).mpr h₃.ne
  have hdvd : p*q*r ∣ D.natAbs :=
    (hpr.mul_left hqr).mul_dvd_of_dvd_of_dvd
      (hpq.mul_dvd_of_dvd_of_dvd (hd p hp h₁ (by omega)) (hd q hq (by omega) (by omega)))
      (hd r hr (by omega) h₄)
  have hb : 9*n^2 < p*q*r := calc
    _ < (n+1)*(n+1)*(n+1) := by nlinarith [Nat.mul_le_mul_right (n*n) hn]
    _ ≤ p*q*r := Nat.mul_le_mul (Nat.mul_le_mul h₁.le (by omega)) (by omega)
  by_contra h
  exact (hD.trans hb).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hdvd)

end TaylorGalois.Catalan.Pair
