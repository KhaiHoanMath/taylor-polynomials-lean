import TaylorGalois.RandomSmoothPart

/-!
# Divisor witnesses for a large smooth part

Prime factors of degree at most ℓ can be accumulated until any prescribed
degree threshold u is reached. The first such divisor has degree between
u and u+ℓ. This is the stopping-divisor argument in BSK Lemma 9.1.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

theorem exists_bounded_weight_submultiset {α : Type*} (w : α → ℕ)
    (s : Multiset α) (ℓ : ℕ) (hℓ : ∀ a ∈ s, w a ≤ ℓ) (u : ℕ)
    (hu : u ≤ (s.map w).sum) :
    ∃ t : Multiset α, t ≤ s ∧ u ≤ (t.map w).sum ∧ (t.map w).sum ≤ u+ℓ := by
  induction s using Multiset.induction_on generalizing u with
  | empty =>
    have : u=0 := by simpa using hu
    subst u
    exact ⟨0,le_rfl,by simp,by simp⟩
  | @cons a s ih =>
    by_cases ha : u ≤ w a
    · refine ⟨{a}, ?_, ?_, ?_⟩
      · exact Multiset.cons_le_cons a (Multiset.zero_le _)
      · simpa using ha
      · simpa using (hℓ a (Multiset.mem_cons_self _ _)).trans (Nat.le_add_left ℓ u)
    · have hsℓ : ∀ b ∈ s, w b ≤ ℓ :=
        fun b hb => hℓ b (Multiset.mem_cons_of_mem hb)
      have hus : u-w a ≤ (s.map w).sum := by
        simp only [Multiset.map_cons,Multiset.sum_cons] at hu
        omega
      obtain ⟨t,ht,htlo,hthi⟩ := ih hsℓ (u-w a) hus
      refine ⟨a ::ₘ t, Multiset.cons_le_cons a ht, ?_, ?_⟩ <;>
        simp only [Multiset.map_cons,Multiset.sum_cons] <;> omega

variable {K : Type*} [Field K]

theorem factorPart_degree_witness (S : K[X] → Prop) {f : K[X]} (hf : f.Monic)
    (ℓ u : ℕ) (hℓ : ∀ P, S P → Irreducible P → P.natDegree ≤ ℓ)
    (hu : u ≤ (factorPart S f).natDegree) :
    ∃ D : K[X], D.Monic ∧ D ∣ f ∧ factorPart S D=D ∧
      u ≤ D.natDegree ∧ D.natDegree ≤ u+ℓ := by
  let s := normalizedFactors (factorPart S f)
  have hs (P : K[X]) (hP : P ∈ s) : P ∈ normalizedFactors f ∧ S P := by
    simpa only [s,normalizedFactors_factorPart,Multiset.mem_filter] using hP
  have hsm (P : K[X]) (hP : P ∈ s) : P.Monic := monic_of_mem_normalizedFactors (hs P hP).1
  have hsum : (s.map natDegree).sum = (factorPart S f).natDegree := by
    rw [← natDegree_multiset_prod_of_monic s hsm,
      monic_prod_normalizedFactors K (factorPart_monic S f)]
  obtain ⟨t,ht,htlo,hthi⟩ := exists_bounded_weight_submultiset natDegree s ℓ
    (fun P hP => hℓ P (hs P hP).2 (irreducible_of_normalized_factor P (hs P hP).1))
    u (hu.trans_eq hsum.symm)
  have htm (P : K[X]) (hP : P ∈ t) : P.Monic := hsm P (Multiset.mem_of_le ht hP)
  have hm : t.prod.Monic := by
    simpa only [id_eq,Multiset.map_id'] using monic_multiset_prod_of_monic t id htm
  have hn : normalizedFactors t.prod=t := by
    rw [normalizedFactors_prod_eq t (fun P hP =>
      irreducible_of_normalized_factor P (hs P (Multiset.mem_of_le ht hP)).1)]
    calc
      _ = t.map (fun P => P) := Multiset.map_congr rfl (fun P hP =>
        normalize_normalized_factor P (hs P (Multiset.mem_of_le ht hP)).1)
      _ = _ := Multiset.map_id' _
  refine ⟨t.prod,hm,?_,?_,?_,?_⟩
  · have hd := Multiset.prod_dvd_prod_of_le ht
    rw [monic_prod_normalizedFactors K (factorPart_monic S f)] at hd
    exact hd.trans (factorPart_dvd S hf)
  · apply (factorPart_eq_self_iff S hm).mpr
    intro P hP
    rw [hn] at hP
    exact (hs P (Multiset.mem_of_le ht hP)).2
  · rwa [natDegree_multiset_prod_of_monic t htm]
  · rwa [natDegree_multiset_prod_of_monic t htm]

end TaylorGalois.RandomPolynomial
