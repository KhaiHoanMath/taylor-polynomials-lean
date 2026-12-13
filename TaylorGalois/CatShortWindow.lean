import TaylorGalois.CatShortGlobal
import TaylorGalois.PrimeSupplyPackets

/-!
# The short-interval criterion for Catalan sections

The common divisor condition alone proves primitivity. The two
residue classes then supply an even-length cycle. Finite packets
verify both hypotheses through degree ten million.
-/

open MulAction Polynomial Finset Equiv
open scoped Classical Pointwise

namespace TaylorGalois.Catalan.Pair
variable {n : ℕ}

def interval (n : ℕ) := (Ioc (n+1) (4*n/3)).filter Nat.Prime

theorem mem_interval {p : ℕ} : p ∈ interval n ↔ InWindow n p := by
  rw [interval,mem_filter,mem_Ioc,InWindow]
  exact ⟨fun ⟨⟨hl,hu⟩,hp⟩ => ⟨hp,hl,by omega⟩,fun ⟨hp,hl,hu⟩ => ⟨⟨hl,by omega⟩,hp⟩⟩

def WindowData (n : ℕ) : Prop :=
  (interval n).gcd (fun p => (p-1)/2) = 1 ∧
  (∃ p ∈ interval n, p % 4 = 1) ∧ (∃ q ∈ interval n, q % 4 = 3)

theorem window_of_packet (h : HasPacket n) : WindowData n := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₃,hg⟩ := h
  rw [← mem_interval] at hp hq hr
  refine ⟨?_,⟨p,hp,h₁⟩,q,hq,h₃⟩
  apply Nat.eq_one_of_dvd_one
  apply dvd_trans _ (dvd_of_eq hg)
  exact Nat.dvd_gcd (Nat.dvd_gcd (Finset.gcd_dvd hp) (Finset.gcd_dvd hq)) (Finset.gcd_dvd hr)

theorem window_upto_ten_million (hn : 33 ≤ n) (hu : n ≤ 10000000) : WindowData n :=
  window_of_packet (prime_packets_more hn hu)

/-- The exclusion of two blocks needs no short-interval hypothesis.
The gcd takes care of every proper block of smaller size. -/
theorem primitive (hn : 33 ≤ n) (hg : (interval n).gcd (fun p => (p-1)/2) = 1)
    [hK : Fact (((Q ℚ n).map (algebraMap ℚ (Q ℚ n).SplittingField)).Splits)] :
    IsPreprimitive (Gal.galActionHom (Q ℚ n) (Q ℚ n).SplittingField).range
      ((Q ℚ n).rootSet (Q ℚ n).SplittingField) := by
  let f := Q ℚ n
  let K := f.SplittingField
  let G := (Gal.galActionHom f K).range
  have hi := irreducible_Q (by omega : 0 < n)
  have : IsPretransitive G (f.rootSet K) := gal_range_pretransitive (E := K) f hi
  have hc : Nat.card (f.rootSet K) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hK.out,(Q_monic n).2]
  change IsPreprimitive G (f.rootSet K)
  refine { toIsPretransitive := inferInstance, isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  by_cases hs : B.Subsingleton
  · exact Or.inl hs
  right
  by_contra hu
  have hm : 2 ≤ B.ncard := by
    rw [← B.ncard_le_one_iff_subsingleton] at hs
    omega
  have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by omega)
  have hd := hB.ncard_dvd_card hne
  rw [hc] at hd
  have hle : 3 * B.ncard ≤ n := by
    have h₂ := le_of_not_gt (fun h => hu (hB.eq_univ_of_card_lt h))
    have hlt : 2 * B.ncard < n :=
      lt_of_le_of_ne (by omega) (no_half (n := n) (by omega) B hB)
    obtain ⟨r,hr⟩ := hd
    rw [mul_comm] at hr
    have hr3 : 3 ≤ r := Nat.lt_of_mul_lt_mul_right
      (show 2 * B.ncard < r * B.ncard from hlt.trans_eq hr)
    exact le_trans (Nat.mul_le_mul_right _ hr3) hr.ge


  apply Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hm
  rw [← hg,Finset.dvd_gcd_iff]
  intro p hp
  obtain ⟨hp,hl,hp'⟩ := mem_interval.mp hp
  have hex : ∃ σ ∈ G, σ.IsCycle ∧ σ.support.card = n - (p-1)/2 :=
    image_cycle_rat hp hl (by omega) (by omega) hi.separable
  obtain ⟨σ,hσ,hcy,hsize⟩ := hex
  have he : {x : f.rootSet K | (⟨σ,hσ⟩ : G) • x ≠ x}.ncard = n - (p-1)/2 := by
    rw [← hsize,← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Perm.mem_support]
    rfl
  have hc' := block_dvd_cycle (α := ↥(f.rootSet K)) (g := (⟨σ,hσ⟩ : G)) hcy hB hne (by rw [he]; omega)
  rw [he] at hc'
  have hx := Nat.dvd_sub hd hc'
  rwa [Nat.sub_sub_self (by omega : (p-1)/2 ≤ n)] at hx

theorem symmetric_of_window (hn : 33 ≤ n) (h : WindowData n) :
    Central.image (Q ℚ n) = ⊤ := by
  let f := Q ℚ n
  let K := f.SplittingField
  let hK : Fact ((f.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits f⟩
  have hi := irreducible_Q (by omega : 0 < n)
  have hc : Nat.card (f.rootSet K) = n := by
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hK.out,(Q_monic n).2]
  obtain ⟨hg,⟨p,hp,hp'⟩,q,hq,hq'⟩ := h
  obtain ⟨r,hr,he⟩ : ∃ r ∈ interval n, r % 4 = (2*n+1) % 4 := by
    by_cases ht : 2 ∣ n
    · exact ⟨p,hp,by omega⟩
    · exact ⟨q,hq,by omega⟩
  obtain ⟨hr,hl,hu⟩ := mem_interval.mp hr
  obtain ⟨σ,hσ,hcy,hsize⟩ := image_cycle_rat hr hl (by omega) (by omega) hi.separable
  have hprim := primitive hn hg
  exact symmetric_of_short_even_cycle hprim hσ hcy
    (le_trans (show 2 * σ.support.card ≤ n by omega) hc.ge) (even_iff_two_dvd.mpr (by omega))

theorem symmetric_upto_ten_million (hn : 33 ≤ n) (hu : n ≤ 10000000) :
    Central.image (Q ℚ n) = ⊤ :=
  symmetric_of_window hn (window_upto_ten_million hn hu)

end TaylorGalois.Catalan.Pair
