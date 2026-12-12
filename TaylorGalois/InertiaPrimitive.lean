import TaylorGalois.InertiaApplications
import TaylorGalois.PrimeSupplyFactors

/-!
# Primitivity from the local cycle types

At each proper factorization of the degree it is enough to avoid divisibility
of one inertia index by either factor. The witness prime can vary with the
factorization.
-/

open Polynomial Equiv Equiv.Perm MulAction
open TaylorGalois.Reciprocal TaylorGalois.PrimeSupply TaylorGalois.Central
open scoped Classical

namespace TaylorGalois.Inertia

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}

private theorem cycleOn_left {σ τ : Perm α} (hd : Perm.Disjoint σ τ)
    (hσ : σ.IsCycle) : (σ * τ).IsCycleOn (σ.support : Set α) := by
  have hc : σ.IsCycleOn (σ.support : Set α) := by
    have he : (σ.support : Set α) = {x | σ x ≠ x} := by ext x; simp
    rw [he]
    exact hσ.isCycleOn
  have hf {x : α} (hx : x ∈ (σ.support : Set α)) : τ x = x :=
    (hd x).resolve_left (mem_support.mp hx)
  refine ⟨hc.1.congr (fun x hx => by rw [Perm.mul_apply, hf hx]), ?_⟩
  intro x hx y hy
  obtain ⟨j,hj⟩ := hc.2 hx hy
  exact ⟨j, by rw [hd.commute.mul_zpow, Perm.mul_apply,
    zpow_apply_eq_self_of_apply_eq_self (hf hx) j, hj]⟩

/-- A cycle type filling the degree provides a cyclic subset and a cyclic
complement in the form used by the block criterion. -/
theorem partition_of_cycleType {σ : Perm α} {j k : ℕ}
    (he : σ.cycleType = {j} + {k}) (hn : j+k = Nat.card α) :
    ∃ s : Set α, s.ncard = j ∧ σ.IsCycleOn s ∧ σ.IsCycleOn sᶜ := by
  obtain ⟨τ,v,rfl,hd,hc,hs⟩ := mem_cycleType_iff.mp
    (show j ∈ σ.cycleType from by rw [he]; simp)
  rw [hd.cycleType_mul, hc.cycleType, hs, add_right_inj] at he
  have hv : v.IsCycle := card_cycleType_eq_one.mp (by rw [he]; simp)
  rw [hv.cycleType, Multiset.singleton_inj] at he
  have hu : τ.support ∪ v.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd.disjoint_support, hs, he, hn, Nat.card_eq_fintype_card]
  have hc' : (τ.support : Set α)ᶜ = (v.support : Set α) := by
    ext x
    change x ∉ τ.support ↔ x ∈ v.support
    have h : x ∈ τ.support ∪ v.support := hu.symm ▸ Finset.mem_univ _
    exact ⟨(Finset.mem_union.mp h).resolve_left,
      fun hx hτ => Finset.disjoint_left.mp hd.disjoint_support hτ hx⟩
  refine ⟨τ.support, by rw [Set.ncard_coe_finset, hs], cycleOn_left hd hc, ?_⟩
  rw [hc', hd.commute.eq]
  exact cycleOn_left hd.symm hv

variable {n : ℕ}

/-- A version of the block criterion taking only cycle types as input. -/
theorem primitive_of_types [IsPretransitive G α] (hn : Nat.card α = n)
    (hw : ∀ m r : ℕ, 2 ≤ m → m ≤ r → m*r = n →
      ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧
        ∃ σ ∈ G, σ.cycleType = part j + part (n-j)) :
    IsPreprimitive G α := by
  apply primitive_of_two_cycles
  intro m r hm hmr he
  obtain ⟨j,hj,hjn,h₁,h₂,σ,hσ,hc⟩ := hw m r hm hmr (he.trans hn)
  rw [part, part, if_pos (by omega), if_pos (by omega)] at hc
  obtain ⟨s,hs,hu,hv⟩ := partition_of_cycleType hc (by omega)
  exact ⟨⟨σ,hσ⟩,s,(Set.ncard_pos).mp (by omega),hu,hv,hs.symm ▸ h₁,hs.symm ▸ h₂⟩

variable {F : Type*} [Field F] [CharZero F] {g : F[X]}

/-- Primitivity on the actual roots in a splitting field. -/
theorem primitive_image (hi : Irreducible g) (hd : g.natDegree = n)
    (hw : ∀ m r : ℕ, 2 ≤ m → m ≤ r → m*r = n →
      ∃ j : ℕ, 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j ∧
        ∃ σ ∈ image g, σ.cycleType = part j + part (n-j)) :
    IsPreprimitive (image g) (g.rootSet g.SplittingField) := by
  let : Fact ((g.map (algebraMap F g.SplittingField)).Splits) := ⟨SplittingField.splits g⟩
  have : IsPretransitive (image g) (g.rootSet g.SplittingField) :=
    gal_range_pretransitive (E := g.SplittingField) g hi
  exact primitive_of_types (by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hi.separable (SplittingField.splits g), hd])
    hw


/-- An explicit use of the numerical classification input. Once primitivity
is known, just one central-binomial prime suffices if its index also avoids
the square-root divisor in square degrees. -/
theorem alternating_of_long_type (hprim : IsPreprimitive G α)
    (hclass : MullerAlternatives G) (hn : Nat.card α = n) (hl : 25 < n)
    {j : ℕ} (hj : n < 2*j) (hk : j + n.sqrt < n)
    (hsq : n.sqrt * n.sqrt = n → ¬ n.sqrt ∣ j)
    (hcy : ∃ σ ∈ G, σ.cycleType = part j + part (n-j)) :
    alternatingGroup α ≤ G := by
  by_contra hnot
  have hroot : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  obtain ⟨σ,hσ,hc⟩ := hcy
  rw [part, part, if_pos (by omega), if_pos (by omega)] at hc
  obtain ⟨s,hs,hu,hv⟩ := partition_of_cycleType hc (by omega)
  have hs' := Set.ncard_add_ncard_compl s
  rcases hclass hprim hnot ⟨σ,hσ⟩ s hu hv (by omega) (by omega) with h|h|h|⟨r,_,hr,hd⟩
  · omega
  · rw [hn] at h
    have := Nat.le_sqrt.mpr h
    omega
  · omega
  · rw [hn] at hr
    have hr' : n.sqrt = r := by rw [← hr, Nat.sqrt_eq]
    exact hsq (by rw [hr',hr]) (by rw [hr',← hs]; exact hd)

end TaylorGalois.Inertia

namespace TaylorGalois

open Inertia

variable (F : Type*) [Field F] [NumberField F] {n C b : ℕ} {a : ℤ}

/-- A condition on the least nontrivial divisor suffices for the block
obstruction, independently of the number of prime factors. -/
def PrimeSupply.NoSmallDivisor (b n : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ∣ n → (2 * penalty b)^2 ≤ m

theorem Reciprocal.row_primitive_of_bound (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b C ≤ n) (hF : UnramifiedAbove F n) (hsmall : NoSmallDivisor b n)
    {u : ℕ → ℚ} (hu : ∀ i ≤ n, u i ≠ 0)
    (hv : ∀ p : ℕ, p.Prime → n + C < p → ∀ i ≤ n, padicValRat p (u i) = 0) :
    let f := (row a b n u).map (Rat.castHom F)
    IsPreprimitive (image f) (f.rootSet f.SplittingField) := by
  have hi := row_irreducible_field_of_bound F h hb hn hF hu hv
  obtain ⟨p,_,_,_,wp,-⟩ := witnesses h hb hn
  have hd : ((row a b n u).map (Rat.castHom F)).natDegree = n := by
    rw [natDegree_map, wp.degree hu]
  apply primitive_image hi hd
  intro m r hm hmr he
  have hmd := hsmall m hm ⟨r, he.symm⟩
  obtain ⟨q,j,wq,hq,hj,hjn,h₁,h₂⟩ := avoid_factor h hb hn hmd hmr he
  exact ⟨j,hj,hjn,h₁,h₂,witness_cycles wq hu (hv q wq.prime hq) (hF q wq.prime wq.large)⟩

theorem Binomial.primitive_of_bound (h : a.natAbs.Coprime b) (hb : 2 ≤ b)
    (hn : bound a b 0 ≤ n) (hF : UnramifiedAbove F n) (hsmall : NoSmallDivisor b n) :
    let f := Binomial.B ((a:F)/b) n
    IsPreprimitive (image f) (f.rootSet f.SplittingField) := by
  have hi := irreducible_B_field_of_bound F h hb hn hF
  have hd : b ≠ 0 := by omega
  have ha := nonintegral h hb
  apply primitive_image hi (natDegree_B (admissible_rat F hd ha) n)
  intro m r hm hmr he
  have hmd := hsmall m hm ⟨r, he.symm⟩
  obtain ⟨p,j,w,_,hj,hjn,h₁,h₂⟩ := avoid_factor h hb hn hmd hmr he
  exact ⟨j,hj,hjn,h₁,h₂,binomial_cycles hd ha w (hF p w.prime w.large)⟩

end TaylorGalois
