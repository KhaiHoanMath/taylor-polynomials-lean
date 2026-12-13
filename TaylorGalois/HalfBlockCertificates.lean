import TaylorGalois.HalfBlockCertificates0
import TaylorGalois.HalfBlockCertificates1
import TaylorGalois.HalfBlockCertificates2
import TaylorGalois.HalfBlockCertificates3
import TaylorGalois.HalfBlockCertificates4
import TaylorGalois.HalfBlockCertificates5
import TaylorGalois.HalfBlockCertificates6
import TaylorGalois.HalfBlockCertificates7
import TaylorGalois.HalfBlockCertificates8
import TaylorGalois.HalfBlockCertificates9
import TaylorGalois.HalfBlockCertificates10
import TaylorGalois.HalfBlockCertificates11
import TaylorGalois.HalfBlockCertificates12
import TaylorGalois.HalfBlockCertificates13

/-! The 73 certified intervals cover the complete middle range. -/

namespace TaylorGalois.Primes.HalfBlock

/-- Certified prime data for every degree from 3000 through 1,036,784. -/
theorem covering (n : ℕ) (hn : 3000 ≤ n) (hn' : n ≤ 1036784) :
    ∃ L U : ℕ, 3000 ≤ L ∧ L ≤ n ∧ n ≤ U ∧ Nonempty (DegreeBlock L U) := by
  by_cases h0 : n ≤ 3250
  · exact ⟨3000, 3250, by decide, by omega, h0, ⟨Certificates.block000⟩⟩
  by_cases h1 : n ≤ 3521
  · exact ⟨3251, 3521, by decide, by omega, h1, ⟨Certificates.block001⟩⟩
  by_cases h2 : n ≤ 3815
  · exact ⟨3522, 3815, by decide, by omega, h2, ⟨Certificates.block002⟩⟩
  by_cases h3 : n ≤ 4134
  · exact ⟨3816, 4134, by decide, by omega, h3, ⟨Certificates.block003⟩⟩
  by_cases h4 : n ≤ 4479
  · exact ⟨4135, 4479, by decide, by omega, h4, ⟨Certificates.block004⟩⟩
  by_cases h5 : n ≤ 4853
  · exact ⟨4480, 4853, by decide, by omega, h5, ⟨Certificates.block005⟩⟩
  by_cases h6 : n ≤ 5258
  · exact ⟨4854, 5258, by decide, by omega, h6, ⟨Certificates.block006⟩⟩
  by_cases h7 : n ≤ 5697
  · exact ⟨5259, 5697, by decide, by omega, h7, ⟨Certificates.block007⟩⟩
  by_cases h8 : n ≤ 6172
  · exact ⟨5698, 6172, by decide, by omega, h8, ⟨Certificates.block008⟩⟩
  by_cases h9 : n ≤ 6687
  · exact ⟨6173, 6687, by decide, by omega, h9, ⟨Certificates.block009⟩⟩
  by_cases h10 : n ≤ 7245
  · exact ⟨6688, 7245, by decide, by omega, h10, ⟨Certificates.block010⟩⟩
  by_cases h11 : n ≤ 7849
  · exact ⟨7246, 7849, by decide, by omega, h11, ⟨Certificates.block011⟩⟩
  by_cases h12 : n ≤ 8504
  · exact ⟨7850, 8504, by decide, by omega, h12, ⟨Certificates.block012⟩⟩
  by_cases h13 : n ≤ 9213
  · exact ⟨8505, 9213, by decide, by omega, h13, ⟨Certificates.block013⟩⟩
  by_cases h14 : n ≤ 9981
  · exact ⟨9214, 9981, by decide, by omega, h14, ⟨Certificates.block014⟩⟩
  by_cases h15 : n ≤ 10813
  · exact ⟨9982, 10813, by decide, by omega, h15, ⟨Certificates.block015⟩⟩
  by_cases h16 : n ≤ 11715
  · exact ⟨10814, 11715, by decide, by omega, h16, ⟨Certificates.block016⟩⟩
  by_cases h17 : n ≤ 12692
  · exact ⟨11716, 12692, by decide, by omega, h17, ⟨Certificates.block017⟩⟩
  by_cases h18 : n ≤ 13750
  · exact ⟨12693, 13750, by decide, by omega, h18, ⟨Certificates.block018⟩⟩
  by_cases h19 : n ≤ 14896
  · exact ⟨13751, 14896, by decide, by omega, h19, ⟨Certificates.block019⟩⟩
  by_cases h20 : n ≤ 16138
  · exact ⟨14897, 16138, by decide, by omega, h20, ⟨Certificates.block020⟩⟩
  by_cases h21 : n ≤ 17483
  · exact ⟨16139, 17483, by decide, by omega, h21, ⟨Certificates.block021⟩⟩
  by_cases h22 : n ≤ 18941
  · exact ⟨17484, 18941, by decide, by omega, h22, ⟨Certificates.block022⟩⟩
  by_cases h23 : n ≤ 20520
  · exact ⟨18942, 20520, by decide, by omega, h23, ⟨Certificates.block023⟩⟩
  by_cases h24 : n ≤ 22231
  · exact ⟨20521, 22231, by decide, by omega, h24, ⟨Certificates.block024⟩⟩
  by_cases h25 : n ≤ 24084
  · exact ⟨22232, 24084, by decide, by omega, h25, ⟨Certificates.block025⟩⟩
  by_cases h26 : n ≤ 26092
  · exact ⟨24085, 26092, by decide, by omega, h26, ⟨Certificates.block026⟩⟩
  by_cases h27 : n ≤ 28267
  · exact ⟨26093, 28267, by decide, by omega, h27, ⟨Certificates.block027⟩⟩
  by_cases h28 : n ≤ 30623
  · exact ⟨28268, 30623, by decide, by omega, h28, ⟨Certificates.block028⟩⟩
  by_cases h29 : n ≤ 33176
  · exact ⟨30624, 33176, by decide, by omega, h29, ⟨Certificates.block029⟩⟩
  by_cases h30 : n ≤ 35941
  · exact ⟨33177, 35941, by decide, by omega, h30, ⟨Certificates.block030⟩⟩
  by_cases h31 : n ≤ 38937
  · exact ⟨35942, 38937, by decide, by omega, h31, ⟨Certificates.block031⟩⟩
  by_cases h32 : n ≤ 42182
  · exact ⟨38938, 42182, by decide, by omega, h32, ⟨Certificates.block032⟩⟩
  by_cases h33 : n ≤ 45698
  · exact ⟨42183, 45698, by decide, by omega, h33, ⟨Certificates.block033⟩⟩
  by_cases h34 : n ≤ 49507
  · exact ⟨45699, 49507, by decide, by omega, h34, ⟨Certificates.block034⟩⟩
  by_cases h35 : n ≤ 53633
  · exact ⟨49508, 53633, by decide, by omega, h35, ⟨Certificates.block035⟩⟩
  by_cases h36 : n ≤ 58103
  · exact ⟨53634, 58103, by decide, by omega, h36, ⟨Certificates.block036⟩⟩
  by_cases h37 : n ≤ 62946
  · exact ⟨58104, 62946, by decide, by omega, h37, ⟨Certificates.block037⟩⟩
  by_cases h38 : n ≤ 68192
  · exact ⟨62947, 68192, by decide, by omega, h38, ⟨Certificates.block038⟩⟩
  by_cases h39 : n ≤ 73875
  · exact ⟨68193, 73875, by decide, by omega, h39, ⟨Certificates.block039⟩⟩
  by_cases h40 : n ≤ 80032
  · exact ⟨73876, 80032, by decide, by omega, h40, ⟨Certificates.block040⟩⟩
  by_cases h41 : n ≤ 86702
  · exact ⟨80033, 86702, by decide, by omega, h41, ⟨Certificates.block041⟩⟩
  by_cases h42 : n ≤ 93928
  · exact ⟨86703, 93928, by decide, by omega, h42, ⟨Certificates.block042⟩⟩
  by_cases h43 : n ≤ 101756
  · exact ⟨93929, 101756, by decide, by omega, h43, ⟨Certificates.block043⟩⟩
  by_cases h44 : n ≤ 110236
  · exact ⟨101757, 110236, by decide, by omega, h44, ⟨Certificates.block044⟩⟩
  by_cases h45 : n ≤ 119423
  · exact ⟨110237, 119423, by decide, by omega, h45, ⟨Certificates.block045⟩⟩
  by_cases h46 : n ≤ 129376
  · exact ⟨119424, 129376, by decide, by omega, h46, ⟨Certificates.block046⟩⟩
  by_cases h47 : n ≤ 140158
  · exact ⟨129377, 140158, by decide, by omega, h47, ⟨Certificates.block047⟩⟩
  by_cases h48 : n ≤ 151838
  · exact ⟨140159, 151838, by decide, by omega, h48, ⟨Certificates.block048⟩⟩
  by_cases h49 : n ≤ 164492
  · exact ⟨151839, 164492, by decide, by omega, h49, ⟨Certificates.block049⟩⟩
  by_cases h50 : n ≤ 178200
  · exact ⟨164493, 178200, by decide, by omega, h50, ⟨Certificates.block050⟩⟩
  by_cases h51 : n ≤ 193051
  · exact ⟨178201, 193051, by decide, by omega, h51, ⟨Certificates.block051⟩⟩
  by_cases h52 : n ≤ 209139
  · exact ⟨193052, 209139, by decide, by omega, h52, ⟨Certificates.block052⟩⟩
  by_cases h53 : n ≤ 226568
  · exact ⟨209140, 226568, by decide, by omega, h53, ⟨Certificates.block053⟩⟩
  by_cases h54 : n ≤ 245449
  · exact ⟨226569, 245449, by decide, by omega, h54, ⟨Certificates.block054⟩⟩
  by_cases h55 : n ≤ 265904
  · exact ⟨245450, 265904, by decide, by omega, h55, ⟨Certificates.block055⟩⟩
  by_cases h56 : n ≤ 288063
  · exact ⟨265905, 288063, by decide, by omega, h56, ⟨Certificates.block056⟩⟩
  by_cases h57 : n ≤ 312069
  · exact ⟨288064, 312069, by decide, by omega, h57, ⟨Certificates.block057⟩⟩
  by_cases h58 : n ≤ 338075
  · exact ⟨312070, 338075, by decide, by omega, h58, ⟨Certificates.block058⟩⟩
  by_cases h59 : n ≤ 366249
  · exact ⟨338076, 366249, by decide, by omega, h59, ⟨Certificates.block059⟩⟩
  by_cases h60 : n ≤ 396770
  · exact ⟨366250, 396770, by decide, by omega, h60, ⟨Certificates.block060⟩⟩
  by_cases h61 : n ≤ 429835
  · exact ⟨396771, 429835, by decide, by omega, h61, ⟨Certificates.block061⟩⟩
  by_cases h62 : n ≤ 465655
  · exact ⟨429836, 465655, by decide, by omega, h62, ⟨Certificates.block062⟩⟩
  by_cases h63 : n ≤ 504460
  · exact ⟨465656, 504460, by decide, by omega, h63, ⟨Certificates.block063⟩⟩
  by_cases h64 : n ≤ 546499
  · exact ⟨504461, 546499, by decide, by omega, h64, ⟨Certificates.block064⟩⟩
  by_cases h65 : n ≤ 592041
  · exact ⟨546500, 592041, by decide, by omega, h65, ⟨Certificates.block065⟩⟩
  by_cases h66 : n ≤ 641378
  · exact ⟨592042, 641378, by decide, by omega, h66, ⟨Certificates.block066⟩⟩
  by_cases h67 : n ≤ 694827
  · exact ⟨641379, 694827, by decide, by omega, h67, ⟨Certificates.block067⟩⟩
  by_cases h68 : n ≤ 752730
  · exact ⟨694828, 752730, by decide, by omega, h68, ⟨Certificates.block068⟩⟩
  by_cases h69 : n ≤ 815458
  · exact ⟨752731, 815458, by decide, by omega, h69, ⟨Certificates.block069⟩⟩
  by_cases h70 : n ≤ 883413
  · exact ⟨815459, 883413, by decide, by omega, h70, ⟨Certificates.block070⟩⟩
  by_cases h71 : n ≤ 957031
  · exact ⟨883414, 957031, by decide, by omega, h71, ⟨Certificates.block071⟩⟩
  exact ⟨957032, 1036784, by decide, by omega, hn', ⟨Certificates.block072⟩⟩

end TaylorGalois.Primes.HalfBlock
