import TaylorGalois.FactorPartitionMerging

/-!
# Arithmetic information preserved by bounded merging

Unique parts persist. A prime larger than the merging bound cannot be
introduced by a multiplier. Every subsum after merging was already a
subsum before merging. These are elementary inputs to the cycle and
block-system arguments for random Galois groups.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PermutationMerging
open Multiset
open scoped Classical

theorem IsMerging.part_origin {M k : ℕ} {s t : Multiset ℕ}
    (h : IsMerging M s t) (hk : k ∈ t) :
    ∃ d ∈ s, ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ k = d*m := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hk
  refine ⟨x.1,?_,x.2,(hb x hx).2.1,(hb x hx).2.2,rfl⟩
  exact mem_bind.mpr ⟨x,hx,mem_replicate.mpr ⟨Nat.ne_of_gt (hb x hx).2.1,rfl⟩⟩

theorem IsMerging.unique_part_persists {M d : ℕ} {s t : Multiset ℕ}
    (h : IsMerging M s t) (hd : s.count d = 1) : d ∈ t := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  have hdmem : d ∈ b.bind (fun x => replicate x.2 x.1) :=
    count_pos.mp (hd ▸ Nat.zero_lt_one)
  obtain ⟨x,hx,hdx⟩ := mem_bind.mp hdmem
  have he : x.1 = d := (eq_of_mem_replicate hdx).symm
  have hc := count_le_of_le d (le_bind b (f := fun x => replicate x.2 x.1) hx)
  rw [he,count_replicate_self,hd] at hc
  have hm : x.2 = 1 := by have := (hb x hx).2.1; omega
  exact mem_map.mpr ⟨x,hx,by rw [he,hm,Nat.mul_one]⟩

/-- Removing a unique original part removes one unchanged merged part. -/
theorem IsMerging.erase_unique {M d : ℕ} {s t : Multiset ℕ}
    (h : IsMerging M s t) (hd : s.count d = 1) :
    IsMerging M (s.erase d) (t.erase d) := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  have hdmem : d ∈ b.bind (fun x => replicate x.2 x.1) :=
    count_pos.mp (hd ▸ Nat.zero_lt_one)
  obtain ⟨x,hx,hdx⟩ := mem_bind.mp hdmem
  have he : x.1 = d := (eq_of_mem_replicate hdx).symm
  have hc := count_le_of_le d (le_bind b (f := fun x => replicate x.2 x.1) hx)
  rw [he,count_replicate_self,hd] at hc
  have hm : x.2 = 1 := by have := (hb x hx).2.1; omega
  refine ⟨b.erase x,fun y hy => hb y (mem_of_le (erase_le x b) hy),?_,?_⟩
  · nth_rw 1 [←cons_erase hx]
    simp only [cons_bind,he,hm,replicate_one,singleton_add,erase_cons_head]
  · nth_rw 1 [←cons_erase hx]
    simp only [map_cons,he,hm,Nat.mul_one,erase_cons_head]

/-- A prime larger than the merging bound comes from an original part. -/
theorem IsMerging.prime_part_origin {M p k : ℕ} {s t : Multiset ℕ}
    (h : IsMerging M s t) (hp : p.Prime) (hMp : M < p)
    (hk : k ∈ t) (hpk : p ∣ k) :
    ∃ d ∈ s, p ∣ d ∧ ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ k = d*m := by
  obtain ⟨d,hd,m,hm,hmM,he⟩ := h.part_origin hk
  refine ⟨d,hd,?_,m,hm,hmM,he⟩
  rw [he] at hpk
  rcases hp.dvd_mul.mp hpk with hd | hmdiv
  · exact hd
  · have := Nat.le_of_dvd hm hmdiv
    omega

/-- An original part occurring once and carrying a prime `p > M` alone
remains the only `p`-divisible cycle length after merging. -/
theorem IsMerging.unique_prime_part {M p d : ℕ} {s t : Multiset ℕ}
    (h : IsMerging M s t) (hp : p.Prime) (hMp : M < p)
    (hd : s.count d = 1) (hpd : p ∣ d)
    (honly : ∀ e ∈ s, p ∣ e → e = d) :
    t.filter (fun e => p ∣ e) = {d} := by
  have hdm := h.unique_part_persists hd
  have herase := h.erase_unique hd
  have hn (e : ℕ) (he : e ∈ t.erase d) : ¬p ∣ e := by
    intro hpe
    obtain ⟨a,ha,hpa,_⟩ := herase.prime_part_origin hp hMp he hpe
    have had := honly a (mem_of_le (erase_le d s) ha) hpa
    subst a
    have hc := count_pos.mpr ha
    rw [count_erase_self,hd] at hc
    omega
  rw [←cons_erase hdm,filter_cons_of_pos _ hpd]
  have hz : (t.erase d).filter (fun e => p ∣ e) = 0 := by
    apply filter_eq_nil.mpr
    exact hn
  rw [hz]
  rfl

private theorem submultiset_map_lift {α β : Type*} (f : α → β)
    {u : Multiset β} {b : Multiset α} (hu : u ≤ b.map f) :
    ∃ v : Multiset α, v ≤ b ∧ v.map f = u := by
  classical
  induction u using Multiset.induction_on generalizing b with
  | empty => exact ⟨0,zero_le _,by simp⟩
  | @cons a u ih =>
    have ha : a ∈ b.map f := (subset_of_le hu) (mem_cons_self _ _)
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    have hur : u ≤ (b.erase x).map f := by
      rw [map_erase_of_mem f b hx]
      simpa only [erase_cons_head] using erase_le_erase (f x) hu
    obtain ⟨v,hv,he⟩ := ih hur
    refine ⟨x ::ₘ v,?_,by simp only [map_cons,he]⟩
    exact (cons_le_cons x hv).trans_eq (cons_erase hx)

private theorem bind_mono_left {α β : Type*} (f : α → Multiset β)
    {u v : Multiset α} (h : u ≤ v) : u.bind f ≤ v.bind f := by
  obtain ⟨w,rfl⟩ := exists_add_of_le h
  rw [add_bind]
  exact le_add_right _ _

/-- Every invariant subset size visible after merging is a sum of
original factor degrees. -/
theorem IsMerging.subsum_lifts {M : ℕ} {s t u : Multiset ℕ}
    (h : IsMerging M s t) (hu : u ≤ t) :
    ∃ v : Multiset ℕ, v ≤ s ∧ v.sum = u.sum := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  obtain ⟨c,hc,rfl⟩ := submultiset_map_lift (fun x : ℕ × ℕ => x.1*x.2) hu
  refine ⟨c.bind (fun x => replicate x.2 x.1),bind_mono_left _ hc,?_⟩
  simp only [sum_bind,sum_replicate,nsmul_eq_mul,Nat.cast_id]
  congr 1
  exact map_congr rfl (fun x _ => Nat.mul_comm _ _)

end TaylorGalois.PermutationMerging
