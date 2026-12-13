import TaylorGalois.RandomMultiplicityWitness
import Mathlib.Data.Multiset.Powerset

/-!
# The finite set of monic divisors

Submultisets of normalized factors give all monic divisors.  This proves
the basic divisor-count bounds τ(f) ≤ 2^Ω(f) and τ(fg) ≤ τ(f)τ(g), including
repeated factors. They are the counting input for the fibers of the
smooth-part sieve.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable {K : Type*} [Field K]

def monicDivisors (f : K[X]) : Finset K[X] :=
  (normalizedFactors f).powerset.toFinset.image Multiset.prod

theorem mem_monicDivisors_iff {f D : K[X]} (hf : f.Monic) :
    D ∈ monicDivisors f ↔ D.Monic ∧ D ∣ f := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hu)
    have hm := monic_multiset_prod_of_monic u id
      (fun P hP => monic_of_mem_normalizedFactors (Multiset.mem_of_le hle hP))
    refine ⟨by simpa only [id_eq,Multiset.map_id'] using hm, ?_⟩
    have hd := Multiset.prod_dvd_prod_of_le hle
    rwa [monic_prod_normalizedFactors K hf] at hd
  · rintro ⟨hD,hd⟩
    refine mem_image.mpr ⟨normalizedFactors D, ?_, monic_prod_normalizedFactors K hD⟩
    apply Multiset.mem_toFinset.mpr
    apply Multiset.mem_powerset.mpr
    exact (dvd_iff_normalizedFactors_le_normalizedFactors hD.ne_zero hf.ne_zero).mp hd

theorem monicDivisors_card_le (f : K[X]) :
    (monicDivisors f).card ≤ 2^primeMultiplicity f := by
  calc
    _ ≤ (normalizedFactors f).powerset.toFinset.card := card_image_le
    _ ≤ (normalizedFactors f).powerset.card := Multiset.toFinset_card_le _
    _ = _ := Multiset.card_powerset _

theorem monicDivisors_mono {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hfg : f ∣ g) :
    monicDivisors f ⊆ monicDivisors g := by
  intro D hD
  obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff hf).mp hD
  exact (mem_monicDivisors_iff hg).mpr ⟨hm,hd.trans hfg⟩

theorem exists_split_submultiset {α : Type*} [DecidableEq α]
    {m s t : Multiset α} (h : m ≤ s+t) :
    ∃ u v : Multiset α, u ≤ s ∧ v ≤ t ∧ m = u+v := by
  refine ⟨m ∩ s, m-(m ∩ s), Multiset.inter_le_right, ?_, ?_⟩
  · apply Multiset.le_iff_count.mpr
    intro a
    have hh := Multiset.le_iff_count.mp h a
    simp only [Multiset.count_add,Multiset.count_sub,Multiset.count_inter] at hh ⊢
    omega
  · apply Multiset.ext.mpr
    intro a
    simp only [Multiset.count_add,Multiset.count_sub,Multiset.count_inter]
    omega

theorem monicDivisors_mul_subset {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    monicDivisors (f*g) ⊆
      (monicDivisors f ×ˢ monicDivisors g).image (fun p => p.1*p.2) := by
  intro D hD
  obtain ⟨u,hu,hDu⟩ := mem_image.mp hD
  have hle := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hu)
  rw [normalizedFactors_mul hf.ne_zero hg.ne_zero] at hle
  obtain ⟨v,w,hv,hw,he⟩ := exists_split_submultiset hle
  have hv' : v.prod ∈ monicDivisors f := mem_image.mpr
    ⟨v, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hv), rfl⟩
  have hw' : w.prod ∈ monicDivisors g := mem_image.mpr
    ⟨w, Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hw), rfl⟩
  refine mem_image.mpr ⟨(v.prod,w.prod),mem_product.mpr ⟨hv',hw'⟩,?_⟩
  rw [← Multiset.prod_add, ← he]
  exact hDu

theorem monicDivisors_card_mul_le {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    (monicDivisors (f*g)).card ≤ (monicDivisors f).card*(monicDivisors g).card := by
  calc
    _ ≤ ((monicDivisors f ×ˢ monicDivisors g).image (fun p => p.1*p.2)).card :=
      card_le_card (monicDivisors_mul_subset hf hg)
    _ ≤ (monicDivisors f ×ˢ monicDivisors g).card := card_image_le
    _ = _ := card_product _ _

theorem monicDivisors_card_le_of_multiplicity {f : K[X]} {a b : ℕ}
    (ha : distinctPrimeCount f ≤ a) (hb : repeatedPrimeCount f ≤ b) :
    (monicDivisors f).card ≤ 2^(a+b) := by
  apply (monicDivisors_card_le f).trans
  apply Nat.pow_le_pow_right (by norm_num)
  rw [primeMultiplicity_eq_distinct_add_repeated]
  exact Nat.add_le_add ha hb

end TaylorGalois.RandomPolynomial
