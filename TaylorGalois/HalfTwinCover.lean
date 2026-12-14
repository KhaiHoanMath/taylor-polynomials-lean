import TaylorGalois.HalfTwinCertificate00
import TaylorGalois.HalfTwinCertificate01
import TaylorGalois.HalfTwinCertificate02
import TaylorGalois.HalfTwinCertificate03
import TaylorGalois.HalfTwinCertificate04
import TaylorGalois.HalfTwinCertificate05
import TaylorGalois.HalfTwinCertificate06
import TaylorGalois.HalfTwinCertificate07
import TaylorGalois.HalfTwinCertificate08
import TaylorGalois.HalfTwinCertificate09
import TaylorGalois.HalfTwinCertificate10
import TaylorGalois.HalfTwinCertificate11
import TaylorGalois.HalfTwinCertificate12
import TaylorGalois.HalfTwinCertificate13
import TaylorGalois.HalfTwinCertificate14
import TaylorGalois.HalfTwinCertificate15
import TaylorGalois.HalfTwinCertificate16
import TaylorGalois.HalfTwinCertificate17
import TaylorGalois.HalfTwinCertificate18
import TaylorGalois.HalfTwinCertificate19
import TaylorGalois.HalfTwinCertificate20
import TaylorGalois.HalfTwinCertificate21
import TaylorGalois.HalfTwinCertificate22
import TaylorGalois.HalfTwinCertificate23
import TaylorGalois.HalfTwinCertificate24
import TaylorGalois.HalfTwinCertificate25
import TaylorGalois.HalfTwinCertificate26
import TaylorGalois.HalfTwinCertificate27
import TaylorGalois.HalfTwinCertificate28
import TaylorGalois.HalfTwinCertificate29
import TaylorGalois.HalfTwinCertificate30
import TaylorGalois.HalfTwinCertificate31
import TaylorGalois.HalfTwinCertificate32
import TaylorGalois.HalfTwinCertificate33
import TaylorGalois.HalfTwinCertificate34
import TaylorGalois.HalfTwinCertificate35
import TaylorGalois.HalfTwinCertificate36
import TaylorGalois.HalfTwinCertificate37
import TaylorGalois.HalfTwinCertificate38
import TaylorGalois.HalfTwinCertificate39
import TaylorGalois.HalfTwinCertificate40
import TaylorGalois.HalfTwinCertificate41
import TaylorGalois.HalfTwinCertificate42
import TaylorGalois.HalfTwinCertificate43
import TaylorGalois.HalfTwinCertificate44
import TaylorGalois.HalfTwinCertificate45
import TaylorGalois.HalfTwinCertificate46
import TaylorGalois.HalfTwinCertificate47
import TaylorGalois.HalfTwinCertificate48
import TaylorGalois.HalfTwinCertificate49
import TaylorGalois.HalfTwinCertificate50
import TaylorGalois.HalfTwinCertificate51
import TaylorGalois.HalfTwinCertificate52
import TaylorGalois.HalfTwinCertificate53
import TaylorGalois.HalfTwinCertificate54
import TaylorGalois.HalfTwinCertificate55
import TaylorGalois.HalfTwinCertificate56
import TaylorGalois.HalfTwinCertificate57
import TaylorGalois.HalfTwinCertificate58
import TaylorGalois.HalfTwinCertificate59
import TaylorGalois.HalfTwinCertificate60
import TaylorGalois.HalfTwinCertificate61
import TaylorGalois.HalfTwinCertificate62
import TaylorGalois.HalfTwinCertificate63
import TaylorGalois.HalfTwinCertificate64
import TaylorGalois.HalfTwinCertificate65
import TaylorGalois.HalfTwinCertificate66
import TaylorGalois.HalfTwinCertificate67
import TaylorGalois.HalfTwinCertificate68
import TaylorGalois.HalfTwinCertificate69
import TaylorGalois.HalfTwinCertificate70
import TaylorGalois.HalfTwinCertificate71
import TaylorGalois.HalfTwinCertificate72
import TaylorGalois.HalfTwinCertificate73
import TaylorGalois.HalfTwinCertificate74
import TaylorGalois.HalfTwinCertificate75
import TaylorGalois.HalfTwinCertificate76
import TaylorGalois.HalfTwinCertificate77
import TaylorGalois.HalfTwinCertificate78
import TaylorGalois.HalfTwinCertificate79
import TaylorGalois.HalfTwinCertificate80
import TaylorGalois.HalfTwinCertificate81
import TaylorGalois.HalfTwinCertificate82
import TaylorGalois.HalfTwinCertificate83
import TaylorGalois.HalfTwinCertificate84
import TaylorGalois.HalfTwinCertificate85
import TaylorGalois.HalfTwinCertificate86
import TaylorGalois.HalfTwinCertificate87
import TaylorGalois.HalfTwinCertificate88
import TaylorGalois.HalfTwinCertificate89
import TaylorGalois.HalfTwinCertificate90
import TaylorGalois.HalfTwinCertificate91

/-! The certified twin-prime blocks cover the entire remaining finite interval. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace TaylorGalois.Primes.HalfTwin

theorem exists_block {n : ℕ} (hlo : 1036785≤n) (hhi : n<2^80) :
    ∃ L U, 3000≤L ∧ L≤n ∧ n≤U ∧ Nonempty (DegreeBlock L U) := by
  by_cases h183 : n≤1179795705281173
  · by_cases h91 : n≤34974275375
    · by_cases h45 : n≤190423116
      · by_cases h22 : n≤14050927
        · by_cases h11 : n≤4039302
          · by_cases h5 : n≤2046434
            · by_cases h2 : n≤1456610
              · by_cases h1 : n≤1300544
                · by_cases h0 : n≤1161199
                  · exact ⟨1036785,1161199,by decide,by omega,by omega,⟨Certificate00.block000⟩⟩
                  · exact ⟨1161200,1300544,by decide,by omega,by omega,⟨Certificate00.block001⟩⟩
                · exact ⟨1300545,1456610,by decide,by omega,by omega,⟨Certificate00.block002⟩⟩
              · by_cases h4 : n≤1827173
                · by_cases h3 : n≤1631404
                  · exact ⟨1456611,1631404,by decide,by omega,by omega,⟨Certificate00.block003⟩⟩
                  · exact ⟨1631405,1827173,by decide,by omega,by omega,⟨Certificate01.block004⟩⟩
                · exact ⟨1827174,2046434,by decide,by omega,by omega,⟨Certificate01.block005⟩⟩
            · by_cases h8 : n≤2875094
              · by_cases h7 : n≤2567048
                · by_cases h6 : n≤2292007
                  · exact ⟨2046435,2292007,by decide,by omega,by omega,⟨Certificate01.block006⟩⟩
                  · exact ⟨2292008,2567048,by decide,by omega,by omega,⟨Certificate01.block007⟩⟩
                · exact ⟨2567049,2875094,by decide,by omega,by omega,⟨Certificate02.block008⟩⟩
              · by_cases h10 : n≤3606519
                · by_cases h9 : n≤3220106
                  · exact ⟨2875095,3220106,by decide,by omega,by omega,⟨Certificate02.block009⟩⟩
                  · exact ⟨3220107,3606519,by decide,by omega,by omega,⟨Certificate02.block010⟩⟩
                · exact ⟨3606520,4039302,by decide,by omega,by omega,⟨Certificate02.block011⟩⟩
          · by_cases h17 : n≤7972871
            · by_cases h14 : n≤5674931
              · by_cases h13 : n≤5066902
                · by_cases h12 : n≤4524019
                  · exact ⟨4039303,4524019,by decide,by omega,by omega,⟨Certificate03.block012⟩⟩
                  · exact ⟨4524020,5066902,by decide,by omega,by omega,⟨Certificate03.block013⟩⟩
                · exact ⟨5066903,5674931,by decide,by omega,by omega,⟨Certificate03.block014⟩⟩
              · by_cases h16 : n≤7118634
                · by_cases h15 : n≤6355923
                  · exact ⟨5674932,6355923,by decide,by omega,by omega,⟨Certificate03.block015⟩⟩
                  · exact ⟨6355924,7118634,by decide,by omega,by omega,⟨Certificate04.block016⟩⟩
                · exact ⟨7118635,7972871,by decide,by omega,by omega,⟨Certificate04.block017⟩⟩
            · by_cases h20 : n≤11201312
              · by_cases h19 : n≤10001171
                · by_cases h18 : n≤8929616
                  · exact ⟨7972872,8929616,by decide,by omega,by omega,⟨Certificate04.block018⟩⟩
                  · exact ⟨8929617,10001171,by decide,by omega,by omega,⟨Certificate04.block019⟩⟩
                · exact ⟨10001172,11201312,by decide,by omega,by omega,⟨Certificate05.block020⟩⟩
              · by_cases h21 : n≤12545470
                · exact ⟨11201313,12545470,by decide,by omega,by omega,⟨Certificate05.block021⟩⟩
                · exact ⟨12545471,14050927,by decide,by omega,by omega,⟨Certificate05.block022⟩⟩
        · by_cases h34 : n≤54742091
          · by_cases h28 : n≤27734044
            · by_cases h25 : n≤19740543
              · by_cases h24 : n≤17625484
                · by_cases h23 : n≤15737039
                  · exact ⟨14050928,15737039,by decide,by omega,by omega,⟨Certificate05.block023⟩⟩
                  · exact ⟨15737040,17625484,by decide,by omega,by omega,⟨Certificate06.block024⟩⟩
                · exact ⟨17625485,19740543,by decide,by omega,by omega,⟨Certificate06.block025⟩⟩
              · by_cases h27 : n≤24762539
                · by_cases h26 : n≤22109409
                  · exact ⟨19740544,22109409,by decide,by omega,by omega,⟨Certificate06.block026⟩⟩
                  · exact ⟨22109410,24762539,by decide,by omega,by omega,⟨Certificate06.block027⟩⟩
                · exact ⟨24762540,27734044,by decide,by omega,by omega,⟨Certificate07.block028⟩⟩
            · by_cases h31 : n≤38964337
              · by_cases h30 : n≤34789586
                · by_cases h29 : n≤31062130
                  · exact ⟨27734045,31062130,by decide,by omega,by omega,⟨Certificate07.block029⟩⟩
                  · exact ⟨31062131,34789586,by decide,by omega,by omega,⟨Certificate07.block030⟩⟩
                · exact ⟨34789587,38964337,by decide,by omega,by omega,⟨Certificate07.block031⟩⟩
              · by_cases h33 : n≤48876866
                · by_cases h32 : n≤43640058
                  · exact ⟨38964338,43640058,by decide,by omega,by omega,⟨Certificate08.block032⟩⟩
                  · exact ⟨43640059,48876866,by decide,by omega,by omega,⟨Certificate08.block033⟩⟩
                · exact ⟨48876867,54742091,by decide,by omega,by omega,⟨Certificate08.block034⟩⟩
          · by_cases h40 : n≤108051188
            · by_cases h37 : n≤76908699
              · by_cases h36 : n≤68668481
                · by_cases h35 : n≤61311143
                  · exact ⟨54742092,61311143,by decide,by omega,by omega,⟨Certificate08.block035⟩⟩
                  · exact ⟨61311144,68668481,by decide,by omega,by omega,⟨Certificate09.block036⟩⟩
                · exact ⟨68668482,76908699,by decide,by omega,by omega,⟨Certificate09.block037⟩⟩
              · by_cases h39 : n≤96474274
                · by_cases h38 : n≤86137744
                  · exact ⟨76908700,86137744,by decide,by omega,by omega,⟨Certificate09.block038⟩⟩
                  · exact ⟨86137745,96474274,by decide,by omega,by omega,⟨Certificate09.block039⟩⟩
                · exact ⟨96474275,108051188,by decide,by omega,by omega,⟨Certificate10.block040⟩⟩
            · by_cases h43 : n≤151804141
              · by_cases h42 : n≤135539411
                · by_cases h41 : n≤121017331
                  · exact ⟨108051189,121017331,by decide,by omega,by omega,⟨Certificate10.block041⟩⟩
                  · exact ⟨121017332,135539411,by decide,by omega,by omega,⟨Certificate10.block042⟩⟩
                · exact ⟨135539412,151804141,by decide,by omega,by omega,⟨Certificate10.block043⟩⟩
              · by_cases h44 : n≤170020639
                · exact ⟨151804142,170020639,by decide,by omega,by omega,⟨Certificate11.block044⟩⟩
                · exact ⟨170020640,190423116,by decide,by omega,by omega,⟨Certificate11.block045⟩⟩
      · by_cases h68 : n≤2580680278
        · by_cases h57 : n≤741883908
          · by_cases h51 : n≤375861473
            · by_cases h48 : n≤267530771
              · by_cases h47 : n≤238866759
                · by_cases h46 : n≤213273891
                  · exact ⟨190423117,213273891,by decide,by omega,by omega,⟨Certificate11.block046⟩⟩
                  · exact ⟨213273892,238866759,by decide,by omega,by omega,⟨Certificate11.block047⟩⟩
                · exact ⟨238866760,267530771,by decide,by omega,by omega,⟨Certificate12.block048⟩⟩
              · by_cases h50 : n≤335590600
                · by_cases h49 : n≤299634464
                  · exact ⟨267530772,299634464,by decide,by omega,by omega,⟨Certificate12.block049⟩⟩
                  · exact ⟨299634465,335590600,by decide,by omega,by omega,⟨Certificate12.block050⟩⟩
                · exact ⟨335590601,375861473,by decide,by omega,by omega,⟨Certificate12.block051⟩⟩
            · by_cases h54 : n≤528058310
              · by_cases h53 : n≤471480633
                · by_cases h52 : n≤420964850
                  · exact ⟨375861474,420964850,by decide,by omega,by omega,⟨Certificate13.block052⟩⟩
                  · exact ⟨420964851,471480633,by decide,by omega,by omega,⟨Certificate13.block053⟩⟩
                · exact ⟨471480634,528058310,by decide,by omega,by omega,⟨Certificate13.block054⟩⟩
              · by_cases h56 : n≤662396346
                · by_cases h55 : n≤591425308
                  · exact ⟨528058311,591425308,by decide,by omega,by omega,⟨Certificate13.block055⟩⟩
                  · exact ⟨591425309,662396346,by decide,by omega,by omega,⟨Certificate14.block056⟩⟩
                · exact ⟨662396347,741883908,by decide,by omega,by omega,⟨Certificate14.block057⟩⟩
          · by_cases h63 : n≤1464347293
            · by_cases h60 : n≤1042293478
              · by_cases h59 : n≤930619176
                · by_cases h58 : n≤830909978
                  · exact ⟨741883909,830909978,by decide,by omega,by omega,⟨Certificate14.block058⟩⟩
                  · exact ⟨830909979,930619176,by decide,by omega,by omega,⟨Certificate14.block059⟩⟩
                · exact ⟨930619177,1042293478,by decide,by omega,by omega,⟨Certificate15.block060⟩⟩
              · by_cases h62 : n≤1307452940
                · by_cases h61 : n≤1167368696
                  · exact ⟨1042293479,1167368696,by decide,by omega,by omega,⟨Certificate15.block061⟩⟩
                  · exact ⟨1167368697,1307452940,by decide,by omega,by omega,⟨Certificate15.block062⟩⟩
                · exact ⟨1307452941,1464347293,by decide,by omega,by omega,⟨Certificate15.block063⟩⟩
            · by_cases h66 : n≤2057302516
              · by_cases h65 : n≤1836877246
                · by_cases h64 : n≤1640068969
                  · exact ⟨1464347294,1640068969,by decide,by omega,by omega,⟨Certificate16.block064⟩⟩
                  · exact ⟨1640068970,1836877246,by decide,by omega,by omega,⟨Certificate16.block065⟩⟩
                · exact ⟨1836877247,2057302516,by decide,by omega,by omega,⟨Certificate16.block066⟩⟩
              · by_cases h67 : n≤2304178819
                · exact ⟨2057302517,2304178819,by decide,by omega,by omega,⟨Certificate16.block067⟩⟩
                · exact ⟨2304178820,2580680278,by decide,by omega,by omega,⟨Certificate17.block068⟩⟩
        · by_cases h80 : n≤10054268424
          · by_cases h74 : n≤5093805282
            · by_cases h71 : n≤3625669984
              · by_cases h70 : n≤3237205342
                · by_cases h69 : n≤2890361912
                  · exact ⟨2580680279,2890361912,by decide,by omega,by omega,⟨Certificate17.block069⟩⟩
                  · exact ⟨2890361913,3237205342,by decide,by omega,by omega,⟨Certificate17.block070⟩⟩
                · exact ⟨3237205343,3625669984,by decide,by omega,by omega,⟨Certificate17.block071⟩⟩
              · by_cases h73 : n≤4548040430
                · by_cases h72 : n≤4060750383
                  · exact ⟨3625669985,4060750383,by decide,by omega,by omega,⟨Certificate18.block072⟩⟩
                  · exact ⟨4060750384,4548040430,by decide,by omega,by omega,⟨Certificate18.block073⟩⟩
                · exact ⟨4548040431,5093805282,by decide,by omega,by omega,⟨Certificate18.block074⟩⟩
            · by_cases h77 : n≤7156429669
              · by_cases h76 : n≤6389669347
                · by_cases h75 : n≤5705061916
                  · exact ⟨5093805283,5705061916,by decide,by omega,by omega,⟨Certificate18.block075⟩⟩
                  · exact ⟨5705061917,6389669347,by decide,by omega,by omega,⟨Certificate19.block076⟩⟩
                · exact ⟨6389669348,7156429669,by decide,by omega,by omega,⟨Certificate19.block077⟩⟩
              · by_cases h79 : n≤8977025378
                · by_cases h78 : n≤8015201230
                  · exact ⟨7156429670,8015201230,by decide,by omega,by omega,⟨Certificate19.block078⟩⟩
                  · exact ⟨8015201231,8977025378,by decide,by omega,by omega,⟨Certificate19.block079⟩⟩
                · exact ⟨8977025379,10054268424,by decide,by omega,by omega,⟨Certificate20.block080⟩⟩
          · by_cases h86 : n≤19845343104
            · by_cases h83 : n≤14125523231
              · by_cases h82 : n≤12612074313
                · by_cases h81 : n≤11260780636
                  · exact ⟨10054268425,11260780636,by decide,by omega,by omega,⟨Certificate20.block081⟩⟩
                  · exact ⟨11260780637,12612074313,by decide,by omega,by omega,⟨Certificate20.block082⟩⟩
                · exact ⟨12612074314,14125523231,by decide,by omega,by omega,⟨Certificate20.block083⟩⟩
              · by_cases h85 : n≤17719056342
                · by_cases h84 : n≤15820586019
                  · exact ⟨14125523232,15820586019,by decide,by omega,by omega,⟨Certificate21.block084⟩⟩
                  · exact ⟨15820586020,17719056342,by decide,by omega,by omega,⟨Certificate21.block085⟩⟩
                · exact ⟨17719056343,19845343104,by decide,by omega,by omega,⟨Certificate21.block086⟩⟩
            · by_cases h89 : n≤27881278199
              · by_cases h88 : n≤24893998391
                · by_cases h87 : n≤22226784277
                  · exact ⟨19845343105,22226784277,by decide,by omega,by omega,⟨Certificate21.block087⟩⟩
                  · exact ⟨22226784278,24893998391,by decide,by omega,by omega,⟨Certificate22.block088⟩⟩
                · exact ⟨24893998392,27881278199,by decide,by omega,by omega,⟨Certificate22.block089⟩⟩
              · by_cases h90 : n≤31227031584
                · exact ⟨27881278200,31227031584,by decide,by omega,by omega,⟨Certificate22.block090⟩⟩
                · exact ⟨31227031585,34974275375,by decide,by omega,by omega,⟨Certificate22.block091⟩⟩
    · by_cases h137 : n≤6423589330570
      · by_cases h114 : n≤473983525207
        · by_cases h103 : n≤136258937230
          · by_cases h97 : n≤69033018137
            · by_cases h94 : n≤49136338756
              · by_cases h93 : n≤43871731032
                · by_cases h92 : n≤39171188421
                  · exact ⟨34974275376,39171188421,by decide,by omega,by omega,⟨Certificate23.block092⟩⟩
                  · exact ⟨39171188422,43871731032,by decide,by omega,by omega,⟨Certificate23.block093⟩⟩
                · exact ⟨43871731033,49136338756,by decide,by omega,by omega,⟨Certificate23.block094⟩⟩
              · by_cases h96 : n≤61636623336
                · by_cases h95 : n≤55032699407
                  · exact ⟨49136338757,55032699407,by decide,by omega,by omega,⟨Certificate23.block095⟩⟩
                  · exact ⟨55032699408,61636623336,by decide,by omega,by omega,⟨Certificate24.block096⟩⟩
                · exact ⟨61636623337,69033018137,by decide,by omega,by omega,⟨Certificate24.block097⟩⟩
            · by_cases h100 : n≤96986420107
              · by_cases h99 : n≤86595017952
                · by_cases h98 : n≤77316980314
                  · exact ⟨69033018138,77316980314,by decide,by omega,by omega,⟨Certificate24.block098⟩⟩
                  · exact ⟨77316980315,86595017952,by decide,by omega,by omega,⟨Certificate24.block099⟩⟩
                · exact ⟨86595017953,96986420107,by decide,by omega,by omega,⟨Certificate25.block100⟩⟩
              · by_cases h102 : n≤121659765383
                · by_cases h101 : n≤108624790520
                  · exact ⟨96986420108,108624790520,by decide,by omega,by omega,⟨Certificate25.block101⟩⟩
                  · exact ⟨108624790521,121659765383,by decide,by omega,by omega,⟨Certificate25.block102⟩⟩
                · exact ⟨121659765384,136258937230,by decide,by omega,by omega,⟨Certificate25.block103⟩⟩
          · by_cases h109 : n≤268950981368
            · by_cases h106 : n≤191433996166
              · by_cases h105 : n≤170923210862
                · by_cases h104 : n≤152610009698
                  · exact ⟨136258937231,152610009698,by decide,by omega,by omega,⟨Certificate26.block104⟩⟩
                  · exact ⟨152610009699,170923210862,by decide,by omega,by omega,⟨Certificate26.block105⟩⟩
                · exact ⟨170923210863,191433996166,by decide,by omega,by omega,⟨Certificate26.block106⟩⟩
              · by_cases h108 : n≤240134804792
                · by_cases h107 : n≤214406075707
                  · exact ⟨191433996167,214406075707,by decide,by omega,by omega,⟨Certificate26.block107⟩⟩
                  · exact ⟨214406075708,240134804792,by decide,by omega,by omega,⟨Certificate27.block108⟩⟩
                · exact ⟨240134804793,268950981368,by decide,by omega,by omega,⟨Certificate27.block109⟩⟩
            · by_cases h112 : n≤377856764354
              · by_cases h111 : n≤337372111030
                · by_cases h110 : n≤301225099133
                  · exact ⟨268950981369,301225099133,by decide,by omega,by omega,⟨Certificate27.block110⟩⟩
                  · exact ⟨301225099134,337372111030,by decide,by omega,by omega,⟨Certificate27.block111⟩⟩
                · exact ⟨337372111031,377856764354,by decide,by omega,by omega,⟨Certificate28.block112⟩⟩
              · by_cases h113 : n≤423199576077
                · exact ⟨377856764355,423199576077,by decide,by omega,by omega,⟨Certificate28.block113⟩⟩
                · exact ⟨423199576078,473983525207,by decide,by omega,by omega,⟨Certificate28.block114⟩⟩
        · by_cases h126 : n≤1846628435080
          · by_cases h120 : n≤935559434461
            · by_cases h117 : n≤665912726103
              · by_cases h116 : n≤594564934020
                · by_cases h115 : n≤530861548232
                  · exact ⟨473983525208,530861548232,by decide,by omega,by omega,⟨Certificate28.block115⟩⟩
                  · exact ⟨530861548233,594564934020,by decide,by omega,by omega,⟨Certificate29.block116⟩⟩
                · exact ⟨594564934021,665912726103,by decide,by omega,by omega,⟨Certificate29.block117⟩⟩
              · by_cases h119 : n≤835320923625
                · by_cases h118 : n≤745822253236
                  · exact ⟨665912726104,745822253236,by decide,by omega,by omega,⟨Certificate29.block118⟩⟩
                  · exact ⟨745822253237,835320923625,by decide,by omega,by omega,⟨Certificate29.block119⟩⟩
                · exact ⟨835320923626,935559434461,by decide,by omega,by omega,⟨Certificate30.block120⟩⟩
            · by_cases h123 : n≤1314393645140
              · by_cases h122 : n≤1173565754589
                · by_cases h121 : n≤1047826566597
                  · exact ⟨935559434462,1047826566597,by decide,by omega,by omega,⟨Certificate30.block121⟩⟩
                  · exact ⟨1047826566598,1173565754589,by decide,by omega,by omega,⟨Certificate30.block122⟩⟩
                · exact ⟨1173565754590,1314393645140,by decide,by omega,by omega,⟨Certificate30.block123⟩⟩
              · by_cases h125 : n≤1648775388464
                · by_cases h124 : n≤1472120882557
                  · exact ⟨1314393645141,1472120882557,by decide,by omega,by omega,⟨Certificate31.block124⟩⟩
                  · exact ⟨1472120882558,1648775388464,by decide,by omega,by omega,⟨Certificate31.block125⟩⟩
                · exact ⟨1648775388465,1846628435080,by decide,by omega,by omega,⟨Certificate31.block126⟩⟩
          · by_cases h132 : n≤3644917096271
            · by_cases h129 : n≤2594379994041
              · by_cases h128 : n≤2316410708965
                · by_cases h127 : n≤2068223847290
                  · exact ⟨1846628435081,2068223847290,by decide,by omega,by omega,⟨Certificate31.block127⟩⟩
                  · exact ⟨2068223847291,2316410708965,by decide,by omega,by omega,⟨Certificate32.block128⟩⟩
                · exact ⟨2316410708966,2594379994041,by decide,by omega,by omega,⟨Certificate32.block129⟩⟩
              · by_cases h131 : n≤3254390264527
                · by_cases h130 : n≤2905705593327
                  · exact ⟨2594379994042,2905705593327,by decide,by omega,by omega,⟨Certificate32.block130⟩⟩
                  · exact ⟨2905705593328,3254390264527,by decide,by omega,by omega,⟨Certificate32.block131⟩⟩
                · exact ⟨3254390264528,3644917096271,by decide,by omega,by omega,⟨Certificate33.block132⟩⟩
            · by_cases h135 : n≤5120846086232
              · by_cases h134 : n≤4572184005564
                · by_cases h133 : n≤4082307147824
                  · exact ⟨3644917096272,4082307147824,by decide,by omega,by omega,⟨Certificate33.block133⟩⟩
                  · exact ⟨4082307147825,4572184005564,by decide,by omega,by omega,⟨Certificate33.block134⟩⟩
                · exact ⟨4572184005565,5120846086232,by decide,by omega,by omega,⟨Certificate33.block135⟩⟩
              · by_cases h136 : n≤5735347616580
                · exact ⟨5120846086233,5735347616580,by decide,by omega,by omega,⟨Certificate34.block136⟩⟩
                · exact ⟨5735347616581,6423589330570,by decide,by omega,by omega,⟨Certificate34.block137⟩⟩
      · by_cases h160 : n≤87054713282517
        · by_cases h149 : n≤25026149817896
          · by_cases h143 : n≤12679026340990
            · by_cases h140 : n≤9024680511021
              · by_cases h139 : n≤8057750456268
                · by_cases h138 : n≤7194420050239
                  · exact ⟨6423589330571,7194420050239,by decide,by omega,by omega,⟨Certificate34.block138⟩⟩
                  · exact ⟨7194420050240,8057750456268,by decide,by omega,by omega,⟨Certificate34.block139⟩⟩
                · exact ⟨8057750456269,9024680511021,by decide,by omega,by omega,⟨Certificate35.block140⟩⟩
              · by_cases h142 : n≤11320559233026
                · by_cases h141 : n≤10107642172344
                  · exact ⟨9024680511022,10107642172344,by decide,by omega,by omega,⟨Certificate35.block141⟩⟩
                  · exact ⟨10107642172345,11320559233026,by decide,by omega,by omega,⟨Certificate35.block142⟩⟩
                · exact ⟨11320559233027,12679026340990,by decide,by omega,by omega,⟨Certificate35.block143⟩⟩
            · by_cases h146 : n≤17813119119196
              · by_cases h145 : n≤15904570642139
                · by_cases h144 : n≤14200509501909
                  · exact ⟨12679026340991,14200509501909,by decide,by omega,by omega,⟨Certificate36.block144⟩⟩
                  · exact ⟨14200509501910,15904570642139,by decide,by omega,by omega,⟨Certificate36.block145⟩⟩
                · exact ⟨15904570642140,17813119119196,by decide,by omega,by omega,⟨Certificate36.block146⟩⟩
              · by_cases h148 : n≤22344776623121
                · by_cases h147 : n≤19950693413500
                  · exact ⟨17813119119197,19950693413500,by decide,by omega,by omega,⟨Certificate36.block147⟩⟩
                  · exact ⟨19950693413501,22344776623121,by decide,by omega,by omega,⟨Certificate37.block148⟩⟩
                · exact ⟨22344776623122,25026149817896,by decide,by omega,by omega,⟨Certificate37.block149⟩⟩
          · by_cases h155 : n≤49397182233381
            · by_cases h152 : n≤35159938611359
              · by_cases h151 : n≤31392802331570
                · by_cases h150 : n≤28029287796044
                  · exact ⟨25026149817897,28029287796044,by decide,by omega,by omega,⟨Certificate37.block150⟩⟩
                  · exact ⟨28029287796045,31392802331570,by decide,by omega,by omega,⟨Certificate37.block151⟩⟩
                · exact ⟨31392802331571,35159938611359,by decide,by omega,by omega,⟨Certificate38.block152⟩⟩
              · by_cases h154 : n≤44104626994090
                · by_cases h153 : n≤39379131244723
                  · exact ⟨35159938611360,39379131244723,by decide,by omega,by omega,⟨Certificate38.block153⟩⟩
                  · exact ⟨39379131244724,44104626994090,by decide,by omega,by omega,⟨Certificate38.block154⟩⟩
                · exact ⟨44104626994091,49397182233381,by decide,by omega,by omega,⟨Certificate38.block155⟩⟩
            · by_cases h158 : n≤69399484440781
              · by_cases h157 : n≤61963825393554
                · by_cases h156 : n≤55324844101387
                  · exact ⟨49397182233382,55324844101387,by decide,by omega,by omega,⟨Certificate39.block156⟩⟩
                  · exact ⟨55324844101388,61963825393554,by decide,by omega,by omega,⟨Certificate39.block157⟩⟩
                · exact ⟨61963825393555,69399484440781,by decide,by omega,by omega,⟨Certificate39.block158⟩⟩
              · by_cases h159 : n≤77727422573675
                · exact ⟨69399484440782,77727422573675,by decide,by omega,by omega,⟨Certificate39.block159⟩⟩
                · exact ⟨77727422573676,87054713282517,by decide,by omega,by omega,⟨Certificate40.block160⟩⟩
        · by_cases h172 : n≤339163072986766
          · by_cases h166 : n≤171830567929228
            · by_cases h163 : n≤122305604222583
              · by_cases h162 : n≤109201432341591
                · by_cases h161 : n≤97501278876420
                  · exact ⟨87054713282518,97501278876420,by decide,by omega,by omega,⟨Certificate40.block161⟩⟩
                  · exact ⟨97501278876421,109201432341591,by decide,by omega,by omega,⟨Certificate40.block162⟩⟩
                · exact ⟨109201432341592,122305604222583,by decide,by omega,by omega,⟨Certificate40.block163⟩⟩
              · by_cases h165 : n≤153420149936810
                · by_cases h164 : n≤136982276729294
                  · exact ⟨122305604222584,136982276729294,by decide,by omega,by omega,⟨Certificate41.block164⟩⟩
                  · exact ⟨136982276729295,153420149936810,by decide,by omega,by omega,⟨Certificate41.block165⟩⟩
                · exact ⟨153420149936811,171830567929228,by decide,by omega,by omega,⟨Certificate41.block166⟩⟩
            · by_cases h169 : n≤241409576139677
              · by_cases h168 : n≤215544264410425
                · by_cases h167 : n≤192450236080736
                  · exact ⟨171830567929229,192450236080736,by decide,by omega,by omega,⟨Certificate41.block167⟩⟩
                  · exact ⟨192450236080737,215544264410425,by decide,by omega,by omega,⟨Certificate42.block168⟩⟩
                · exact ⟨215544264410426,241409576139677,by decide,by omega,by omega,⟨Certificate42.block169⟩⟩
              · by_cases h171 : n≤302824172309612
                · by_cases h170 : n≤270378725276439
                  · exact ⟨241409576139678,270378725276439,by decide,by omega,by omega,⟨Certificate42.block170⟩⟩
                  · exact ⟨270378725276440,302824172309612,by decide,by omega,by omega,⟨Certificate42.block171⟩⟩
                · exact ⟨302824172309613,339163072986766,by decide,by omega,by omega,⟨Certificate43.block172⟩⟩
          · by_cases h178 : n≤669447767438001
            · by_cases h175 : n≤476499697805154
              · by_cases h174 : n≤425446158754601
                · by_cases h173 : n≤379862641745179
                  · exact ⟨339163072986767,379862641745179,by decide,by omega,by omega,⟨Certificate43.block173⟩⟩
                  · exact ⟨379862641745180,425446158754601,by decide,by omega,by omega,⟨Certificate43.block174⟩⟩
                · exact ⟨425446158754602,476499697805154,by decide,by omega,by omega,⟨Certificate43.block175⟩⟩
              · by_cases h177 : n≤597721220926786
                · by_cases h176 : n≤533679661541773
                  · exact ⟨476499697805155,533679661541773,by decide,by omega,by omega,⟨Certificate44.block176⟩⟩
                  · exact ⟨533679661541774,597721220926786,by decide,by omega,by omega,⟨Certificate44.block177⟩⟩
                · exact ⟨597721220926787,669447767438001,by decide,by omega,by omega,⟨Certificate44.block178⟩⟩
            · by_cases h181 : n≤940525913011138
              · by_cases h180 : n≤839755279474230
                · by_cases h179 : n≤749781499530562
                  · exact ⟨669447767438002,749781499530562,by decide,by omega,by omega,⟨Certificate44.block179⟩⟩
                  · exact ⟨749781499530563,839755279474230,by decide,by omega,by omega,⟨Certificate45.block180⟩⟩
                · exact ⟨839755279474231,940525913011138,by decide,by omega,by omega,⟨Certificate45.block181⟩⟩
              · by_cases h182 : n≤1053389022572475
                · exact ⟨940525913011139,1053389022572475,by decide,by omega,by omega,⟨Certificate45.block182⟩⟩
                · exact ⟨1053389022572476,1179795705281173,by decide,by omega,by omega,⟨Certificate45.block183⟩⟩
  · by_cases h275 : n≤39798334378696074672
    · by_cases h229 : n≤216688495258354331
      · by_cases h206 : n≤15989001097305827
        · by_cases h195 : n≤4596455743885488
          · by_cases h189 : n≤2328707526966639
            · by_cases h186 : n≤1657528020629269
              · by_cases h185 : n≤1479935732704704
                · by_cases h184 : n≤1321371189914914
                  · exact ⟨1179795705281174,1321371189914914,by decide,by omega,by omega,⟨Certificate46.block184⟩⟩
                  · exact ⟨1321371189914915,1479935732704704,by decide,by omega,by omega,⟨Certificate46.block185⟩⟩
                · exact ⟨1479935732704705,1657528020629269,by decide,by omega,by omega,⟨Certificate46.block186⟩⟩
              · by_cases h188 : n≤2079203149077356
                · by_cases h187 : n≤1856431383104782
                  · exact ⟨1657528020629270,1856431383104782,by decide,by omega,by omega,⟨Certificate46.block187⟩⟩
                  · exact ⟨1856431383104783,2079203149077356,by decide,by omega,by omega,⟨Certificate47.block188⟩⟩
                · exact ⟨2079203149077357,2328707526966639,by decide,by omega,by omega,⟨Certificate47.block189⟩⟩
            · by_cases h192 : n≤3271666408446188
              · by_cases h191 : n≤2921130721826953
                · by_cases h190 : n≤2608152430202636
                  · exact ⟨2328707526966640,2608152430202636,by decide,by omega,by omega,⟨Certificate47.block190⟩⟩
                  · exact ⟨2608152430202637,2921130721826953,by decide,by omega,by omega,⟨Certificate47.block191⟩⟩
                · exact ⟨2921130721826954,3271666408446188,by decide,by omega,by omega,⟨Certificate48.block192⟩⟩
              · by_cases h194 : n≤4103978342754899
                · by_cases h193 : n≤3664266377459731
                  · exact ⟨3271666408446189,3664266377459731,by decide,by omega,by omega,⟨Certificate48.block193⟩⟩
                  · exact ⟨3664266377459732,4103978342754899,by decide,by omega,by omega,⟨Certificate48.block194⟩⟩
                · exact ⟨4103978342754900,4596455743885488,by decide,by omega,by omega,⟨Certificate48.block195⟩⟩
          · by_cases h201 : n≤9072588618725478
            · by_cases h198 : n≤6457689375345552
              · by_cases h197 : n≤5765794085129957
                · by_cases h196 : n≤5148030433151747
                  · exact ⟨4596455743885489,5148030433151747,by decide,by omega,by omega,⟨Certificate49.block196⟩⟩
                  · exact ⟨5148030433151748,5765794085129957,by decide,by omega,by omega,⟨Certificate49.block197⟩⟩
                · exact ⟨5765794085129958,6457689375345552,by decide,by omega,by omega,⟨Certificate49.block198⟩⟩
              · by_cases h200 : n≤8100525552433462
                · by_cases h199 : n≤7232612100387019
                  · exact ⟨6457689375345553,7232612100387019,by decide,by omega,by omega,⟨Certificate49.block199⟩⟩
                  · exact ⟨7232612100387020,8100525552433462,by decide,by omega,by omega,⟨Certificate50.block200⟩⟩
                · exact ⟨8100525552433463,9072588618725478,by decide,by omega,by omega,⟨Certificate50.block201⟩⟩
            · by_cases h204 : n≤12746333782928751
              · by_cases h203 : n≤11380655163329241
                · by_cases h202 : n≤10161299252972536
                  · exact ⟨9072588618725479,10161299252972536,by decide,by omega,by omega,⟨Certificate50.block202⟩⟩
                  · exact ⟨10161299252972537,11380655163329241,by decide,by omega,by omega,⟨Certificate50.block203⟩⟩
                · exact ⟨11380655163329242,12746333782928751,by decide,by omega,by omega,⟨Certificate51.block204⟩⟩
              · by_cases h205 : n≤14275893836880202
                · exact ⟨12746333782928752,14275893836880202,by decide,by omega,by omega,⟨Certificate51.block205⟩⟩
                · exact ⟨14275893836880203,15989001097305827,by decide,by omega,by omega,⟨Certificate51.block206⟩⟩
        · by_cases h218 : n≤62292764419910776
          · by_cases h212 : n≤31559453079294116
            · by_cases h209 : n≤22463395333635683
              · by_cases h208 : n≤20056602976460431
                · by_cases h207 : n≤17907681228982527
                  · exact ⟨15989001097305828,17907681228982527,by decide,by omega,by omega,⟨Certificate51.block207⟩⟩
                  · exact ⟨17907681228982528,20056602976460431,by decide,by omega,by omega,⟨Certificate52.block208⟩⟩
                · exact ⟨20056602976460432,22463395333635683,by decide,by omega,by omega,⟨Certificate52.block209⟩⟩
              · by_cases h211 : n≤28178083106512603
                · by_cases h210 : n≤25159002773671966
                  · exact ⟨22463395333635684,25159002773671966,by decide,by omega,by omega,⟨Certificate52.block210⟩⟩
                  · exact ⟨25159002773671967,28178083106512603,by decide,by omega,by omega,⟨Certificate52.block211⟩⟩
                · exact ⟨28178083106512604,31559453079294116,by decide,by omega,by omega,⟨Certificate53.block212⟩⟩
            · by_cases h215 : n≤44338759295786527
              · by_cases h214 : n≤39588177942666541
                · by_cases h213 : n≤35346587448809411
                  · exact ⟨31559453079294117,35346587448809411,by decide,by omega,by omega,⟨Certificate53.block213⟩⟩
                  · exact ⟨35346587448809412,39588177942666541,by decide,by omega,by omega,⟨Certificate53.block214⟩⟩
                · exact ⟨39588177942666542,44338759295786527,by decide,by omega,by omega,⟨Certificate53.block215⟩⟩
              · by_cases h217 : n≤55618539660634621
                · by_cases h216 : n≤49659410411280911
                  · exact ⟨44338759295786528,49659410411280911,by decide,by omega,by omega,⟨Certificate54.block216⟩⟩
                  · exact ⟨49659410411280912,55618539660634621,by decide,by omega,by omega,⟨Certificate54.block217⟩⟩
                · exact ⟨55618539660634622,62292764419910776,by decide,by omega,by omega,⟨Certificate54.block218⟩⟩
          · by_cases h224 : n≤122954871534842630
            · by_cases h221 : n≤87516848930936409
              · by_cases h220 : n≤78140043688336079
                · by_cases h219 : n≤69767896150300070
                  · exact ⟨62292764419910777,69767896150300070,by decide,by omega,by omega,⟨Certificate54.block219⟩⟩
                  · exact ⟨69767896150300071,78140043688336079,by decide,by omega,by omega,⟨Certificate55.block220⟩⟩
                · exact ⟨78140043688336080,87516848930936409,by decide,by omega,by omega,⟨Certificate55.block221⟩⟩
              · by_cases h223 : n≤109781135298966633
                · by_cases h222 : n≤98018870802648779
                  · exact ⟨87516848930936410,98018870802648779,by decide,by omega,by omega,⟨Certificate55.block222⟩⟩
                  · exact ⟨98018870802648780,109781135298966633,by decide,by omega,by omega,⟨Certificate55.block223⟩⟩
                · exact ⟨109781135298966634,122954871534842630,by decide,by omega,by omega,⟨Certificate56.block224⟩⟩
            · by_cases h227 : n≤172742741755703388
              · by_cases h226 : n≤154234590853306596
                · by_cases h225 : n≤137709456119023746
                  · exact ⟨122954871534842631,137709456119023746,by decide,by omega,by omega,⟨Certificate56.block225⟩⟩
                  · exact ⟨137709456119023747,154234590853306596,by decide,by omega,by omega,⟨Certificate56.block226⟩⟩
                · exact ⟨154234590853306597,172742741755703388,by decide,by omega,by omega,⟨Certificate56.block227⟩⟩
              · by_cases h228 : n≤193471870766387795
                · exact ⟨172742741755703389,193471870766387795,by decide,by omega,by omega,⟨Certificate57.block228⟩⟩
                · exact ⟨193471870766387796,216688495258354331,by decide,by omega,by omega,⟨Certificate57.block229⟩⟩
      · by_cases h252 : n≤2936637735627001833
        · by_cases h241 : n≤844213175387677727
          · by_cases h235 : n≤427704667559325403
            · by_cases h232 : n≤304431734266329236
              · by_cases h231 : n≤271814048452079674
                · by_cases h230 : n≤242691114689356851
                  · exact ⟨216688495258354332,242691114689356851,by decide,by omega,by omega,⟨Certificate57.block230⟩⟩
                  · exact ⟨242691114689356852,271814048452079674,by decide,by omega,by omega,⟨Certificate57.block231⟩⟩
                · exact ⟨271814048452079675,304431734266329236,by decide,by omega,by omega,⟨Certificate58.block232⟩⟩
              · by_cases h234 : n≤381879167463683395
                · by_cases h233 : n≤340963542378288745
                  · exact ⟨304431734266329237,340963542378288745,by decide,by omega,by omega,⟨Certificate58.block233⟩⟩
                  · exact ⟨340963542378288746,381879167463683395,by decide,by omega,by omega,⟨Certificate58.block234⟩⟩
                · exact ⟨381879167463683396,427704667559325403,by decide,by omega,by omega,⟨Certificate58.block235⟩⟩
            · by_cases h238 : n≤600894263184787922
              · by_cases h237 : n≤536512734986417787
                · by_cases h236 : n≤479029227666444452
                  · exact ⟨427704667559325404,479029227666444452,by decide,by omega,by omega,⟨Certificate59.block236⟩⟩
                  · exact ⟨479029227666444453,536512734986417787,by decide,by omega,by omega,⟨Certificate59.block237⟩⟩
                · exact ⟨536512734986417788,600894263184787922,by decide,by omega,by omega,⟨Certificate59.block238⟩⟩
              · by_cases h240 : n≤753761763738997970
                · by_cases h239 : n≤673001574766962473
                  · exact ⟨600894263184787923,673001574766962473,by decide,by omega,by omega,⟨Certificate59.block239⟩⟩
                  · exact ⟨673001574766962474,753761763738997970,by decide,by omega,by omega,⟨Certificate60.block240⟩⟩
                · exact ⟨753761763738997971,844213175387677727,by decide,by omega,by omega,⟨Certificate60.block241⟩⟩
          · by_cases h247 : n≤1666327116711417196
            · by_cases h244 : n≤1186058728071059296
              · by_cases h243 : n≤1058981007206302942
                · by_cases h242 : n≤945518756434199055
                  · exact ⟨844213175387677728,945518756434199055,by decide,by omega,by omega,⟨Certificate60.block242⟩⟩
                  · exact ⟨945518756434199056,1058981007206302942,by decide,by omega,by omega,⟨Certificate60.block243⟩⟩
                · exact ⟨1058981007206302943,1186058728071059296,by decide,by omega,by omega,⟨Certificate61.block244⟩⟩
              · by_cases h246 : n≤1487792068492336782
                · by_cases h245 : n≤1328385775439586412
                  · exact ⟨1186058728071059297,1328385775439586412,by decide,by omega,by omega,⟨Certificate61.block245⟩⟩
                  · exact ⟨1328385775439586413,1487792068492336782,by decide,by omega,by omega,⟨Certificate61.block246⟩⟩
                · exact ⟨1487792068492336783,1666327116711417196,by decide,by omega,by omega,⟨Certificate61.block247⟩⟩
            · by_cases h250 : n≤2341069623427137940
              · by_cases h249 : n≤2090240735202801732
                · by_cases h248 : n≤1866286370716787260
                  · exact ⟨1666327116711417197,1866286370716787260,by decide,by omega,by omega,⟨Certificate62.block248⟩⟩
                  · exact ⟨1866286370716787261,2090240735202801732,by decide,by omega,by omega,⟨Certificate62.block249⟩⟩
                · exact ⟨2090240735202801733,2341069623427137940,by decide,by omega,by omega,⟨Certificate62.block250⟩⟩
              · by_cases h251 : n≤2621997978238394493
                · exact ⟨2341069623427137941,2621997978238394493,by decide,by omega,by omega,⟨Certificate62.block251⟩⟩
                · exact ⟨2621997978238394494,2936637735627001833,by decide,by omega,by omega,⟨Certificate63.block252⟩⟩
        · by_cases h264 : n≤11441070116810312511
          · by_cases h258 : n≤5796402180747950266
            · by_cases h255 : n≤4125764580638972434
              · by_cases h254 : n≤3683718375570511101
                · by_cases h253 : n≤3289034263902242054
                  · exact ⟨2936637735627001834,3289034263902242054,by decide,by omega,by omega,⟨Certificate63.block253⟩⟩
                  · exact ⟨3289034263902242055,3683718375570511101,by decide,by omega,by omega,⟨Certificate63.block254⟩⟩
                · exact ⟨3683718375570511102,4125764580638972434,by decide,by omega,by omega,⟨Certificate63.block255⟩⟩
              · by_cases h257 : n≤5175359089953527023
                · by_cases h256 : n≤4620856330315649127
                  · exact ⟨4125764580638972435,4620856330315649127,by decide,by omega,by omega,⟨Certificate64.block256⟩⟩
                  · exact ⟨4620856330315649128,5175359089953527023,by decide,by omega,by omega,⟨Certificate64.block257⟩⟩
                · exact ⟨5175359089953527024,5796402180747950266,by decide,by omega,by omega,⟨Certificate64.block258⟩⟩
            · by_cases h261 : n≤8143527722993856275
              · by_cases h260 : n≤7271006895530228816
                · by_cases h259 : n≤6491970442437704299
                  · exact ⟨5796402180747950267,6491970442437704299,by decide,by omega,by omega,⟨Certificate64.block259⟩⟩
                  · exact ⟨6491970442437704300,7271006895530228816,by decide,by omega,by omega,⟨Certificate65.block260⟩⟩
                · exact ⟨7271006895530228817,8143527722993856275,by decide,by omega,by omega,⟨Certificate65.block261⟩⟩
              · by_cases h263 : n≤10215241175723493313
                · by_cases h262 : n≤9120751049753119029
                  · exact ⟨8143527722993856276,9120751049753119029,by decide,by omega,by omega,⟨Certificate65.block262⟩⟩
                  · exact ⟨9120751049753119030,10215241175723493313,by decide,by omega,by omega,⟨Certificate65.block263⟩⟩
                · exact ⟨10215241175723493314,11441070116810312511,by decide,by omega,by omega,⟨Certificate66.block264⟩⟩
          · by_cases h270 : n≤22582643739340951582
            · by_cases h267 : n≤16073879757070078737
              · by_cases h266 : n≤14351678354526856015
                · by_cases h265 : n≤12813998530827550013
                  · exact ⟨11441070116810312512,12813998530827550013,by decide,by omega,by omega,⟨Certificate66.block265⟩⟩
                  · exact ⟨12813998530827550014,14351678354526856015,by decide,by omega,by omega,⟨Certificate66.block266⟩⟩
                · exact ⟨14351678354526856016,16073879757070078737,by decide,by omega,by omega,⟨Certificate66.block267⟩⟩
              · by_cases h269 : n≤20163074767268706769
                · by_cases h268 : n≤18002745327918488186
                  · exact ⟨16073879757070078738,18002745327918488186,by decide,by omega,by omega,⟨Certificate67.block268⟩⟩
                  · exact ⟨18002745327918488187,20163074767268706769,by decide,by omega,by omega,⟨Certificate67.block269⟩⟩
                · exact ⟨20163074767268706770,22582643739340951582,by decide,by omega,by omega,⟨Certificate67.block270⟩⟩
            · by_cases h273 : n≤31726988503424804425
              · by_cases h272 : n≤28327668306629289665
                · by_cases h271 : n≤25292560988061865772
                  · exact ⟨22582643739340951583,25292560988061865772,by decide,by omega,by omega,⟨Certificate67.block271⟩⟩
                  · exact ⟨25292560988061865773,28327668306629289665,by decide,by omega,by omega,⟨Certificate68.block272⟩⟩
                · exact ⟨28327668306629289666,31726988503424804425,by decide,by omega,by omega,⟨Certificate68.block273⟩⟩
              · by_cases h274 : n≤35534227123835780957
                · exact ⟨31726988503424804426,35534227123835780957,by decide,by omega,by omega,⟨Certificate68.block274⟩⟩
                · exact ⟨35534227123835780958,39798334378696074672,by decide,by omega,by omega,⟨Certificate68.block275⟩⟩
    · by_cases h321 : n≤7309605511958692555515
      · by_cases h298 : n≤539360847987033589188
        · by_cases h287 : n≤155053355282756875876
          · by_cases h281 : n≤78554855229208586439
            · by_cases h278 : n≤55913794321992718799
              · by_cases h277 : n≤49923030644636356070
                · by_cases h276 : n≤44574134504139603633
                  · exact ⟨39798334378696074673,44574134504139603633,by decide,by omega,by omega,⟨Certificate69.block276⟩⟩
                  · exact ⟨44574134504139603634,49923030644636356070,by decide,by omega,by omega,⟨Certificate69.block277⟩⟩
                · exact ⟨49923030644636356071,55913794321992718799,by decide,by omega,by omega,⟨Certificate69.block278⟩⟩
              · by_cases h280 : n≤70138263597507666463
                · by_cases h279 : n≤62623449640631845056
                  · exact ⟨55913794321992718800,62623449640631845056,by decide,by omega,by omega,⟨Certificate69.block279⟩⟩
                  · exact ⟨62623449640631845057,70138263597507666463,by decide,by omega,by omega,⟨Certificate70.block280⟩⟩
                · exact ⟨70138263597507666464,78554855229208586439,by decide,by omega,by omega,⟨Certificate70.block281⟩⟩
            · by_cases h284 : n≤110363915647461560930
              · by_cases h283 : n≤98539210399519250830
                · by_cases h282 : n≤87981437856713616812
                  · exact ⟨78554855229208586440,87981437856713616812,by decide,by omega,by omega,⟨Certificate70.block282⟩⟩
                  · exact ⟨87981437856713616813,98539210399519250830,by decide,by omega,by omega,⟨Certificate70.block283⟩⟩
                · exact ⟨98539210399519250831,110363915647461560930,by decide,by omega,by omega,⟨Certificate71.block284⟩⟩
              · by_cases h286 : n≤138440495788175782032
                · by_cases h285 : n≤123607585525156948242
                  · exact ⟨110363915647461560931,123607585525156948242,by decide,by omega,by omega,⟨Certificate71.block285⟩⟩
                  · exact ⟨123607585525156948243,138440495788175782032,by decide,by omega,by omega,⟨Certificate71.block286⟩⟩
                · exact ⟨138440495788175782033,155053355282756875876,by decide,by omega,by omega,⟨Certificate71.block287⟩⟩
          · by_cases h293 : n≤306047830070999928321
            · by_cases h290 : n≤217838800330693052113
              · by_cases h289 : n≤194498928866690225100
                · by_cases h288 : n≤173659757916687700982
                  · exact ⟨155053355282756875877,173659757916687700982,by decide,by omega,by omega,⟨Certificate72.block288⟩⟩
                  · exact ⟨173659757916687700983,194498928866690225100,by decide,by omega,by omega,⟨Certificate72.block289⟩⟩
                · exact ⟨194498928866690225101,217838800330693052113,by decide,by omega,by omega,⟨Certificate72.block290⟩⟩
              · by_cases h292 : n≤273256991134821364572
                · by_cases h291 : n≤243979456370376218367
                  · exact ⟨217838800330693052114,243979456370376218367,by decide,by omega,by omega,⟨Certificate72.block291⟩⟩
                  · exact ⟨243979456370376218368,273256991134821364572,by decide,by omega,by omega,⟨Certificate73.block292⟩⟩
                · exact ⟨273256991134821364573,306047830070999928321,by decide,by omega,by omega,⟨Certificate73.block293⟩⟩
            · by_cases h296 : n≤429975165805989787298
              · by_cases h295 : n≤383906398041062310087
                · by_cases h294 : n≤342773569679519919720
                  · exact ⟨306047830070999928322,342773569679519919720,by decide,by omega,by omega,⟨Certificate73.block294⟩⟩
                  · exact ⟨342773569679519919721,383906398041062310087,by decide,by omega,by omega,⟨Certificate73.block295⟩⟩
                · exact ⟨383906398041062310088,429975165805989787298,by decide,by omega,by omega,⟨Certificate74.block296⟩⟩
              · by_cases h297 : n≤481572185702708561774
                · exact ⟨429975165805989787299,481572185702708561774,by decide,by omega,by omega,⟨Certificate74.block297⟩⟩
                · exact ⟨481572185702708561775,539360847987033589188,by decide,by omega,by omega,⟨Certificate74.block298⟩⟩
        · by_cases h310 : n≤2101336915077261815478
          · by_cases h304 : n≤1064602677256885880232
            · by_cases h301 : n≤757763157440727126393
              · by_cases h300 : n≤676574247714934934279
                · by_cases h299 : n≤604084149745477619891
                  · exact ⟨539360847987033589189,604084149745477619891,by decide,by omega,by omega,⟨Certificate74.block299⟩⟩
                  · exact ⟨604084149745477619892,676574247714934934279,by decide,by omega,by omega,⟨Certificate75.block300⟩⟩
                · exact ⟨676574247714934934280,757763157440727126393,by decide,by omega,by omega,⟨Certificate75.block301⟩⟩
              · by_cases h303 : n≤950538104693648107349
                · by_cases h302 : n≤848694736333614381561
                  · exact ⟨757763157440727126394,848694736333614381561,by decide,by omega,by omega,⟨Certificate75.block302⟩⟩
                  · exact ⟨848694736333614381562,950538104693648107349,by decide,by omega,by omega,⟨Certificate75.block303⟩⟩
                · exact ⟨950538104693648107350,1064602677256885880232,by decide,by omega,by omega,⟨Certificate76.block304⟩⟩
            · by_cases h307 : n≤1495690110153162165944
              · by_cases h306 : n≤1335437598351037648164
                · by_cases h305 : n≤1192354998527712185860
                  · exact ⟨1064602677256885880233,1192354998527712185860,by decide,by omega,by omega,⟨Certificate76.block305⟩⟩
                  · exact ⟨1192354998527712185861,1335437598351037648164,by decide,by omega,by omega,⟨Certificate76.block306⟩⟩
                · exact ⟨1335437598351037648165,1495690110153162165944,by decide,by omega,by omega,⟨Certificate76.block307⟩⟩
              · by_cases h309 : n≤1876193674176126620962
                · by_cases h308 : n≤1675172923371541625858
                  · exact ⟨1495690110153162165945,1675172923371541625858,by decide,by omega,by omega,⟨Certificate77.block308⟩⟩
                  · exact ⟨1675172923371541625859,1876193674176126620962,by decide,by omega,by omega,⟨Certificate77.block309⟩⟩
                · exact ⟨1876193674176126620963,2101336915077261815478,by decide,by omega,by omega,⟨Certificate77.block310⟩⟩
          · by_cases h316 : n≤4147666472194063891453
            · by_cases h313 : n≤2952227069425667287898
              · by_cases h312 : n≤2635917026272917221337
                · by_cases h311 : n≤2353497344886533233336
                  · exact ⟨2101336915077261815479,2353497344886533233336,by decide,by omega,by omega,⟨Certificate77.block311⟩⟩
                  · exact ⟨2353497344886533233337,2635917026272917221337,by decide,by omega,by omega,⟨Certificate78.block312⟩⟩
                · exact ⟨2635917026272917221338,2952227069425667287898,by decide,by omega,by omega,⟨Certificate78.block313⟩⟩
              · by_cases h315 : n≤3703273635887557045940
                · by_cases h314 : n≤3306494317756747362446
                  · exact ⟨2952227069425667287899,3306494317756747362446,by decide,by omega,by omega,⟨Certificate78.block314⟩⟩
                  · exact ⟨3306494317756747362447,3703273635887557045940,by decide,by omega,by omega,⟨Certificate78.block315⟩⟩
                · exact ⟨3703273635887557045941,4147666472194063891453,by decide,by omega,by omega,⟨Certificate79.block316⟩⟩
            · by_cases h319 : n≤5827172761446661794893
              · by_cases h318 : n≤5202832822720233745440
                · by_cases h317 : n≤4645386448857351558428
                  · exact ⟨4147666472194063891454,4645386448857351558428,by decide,by omega,by omega,⟨Certificate79.block317⟩⟩
                  · exact ⟨4645386448857351558429,5202832822720233745440,by decide,by omega,by omega,⟨Certificate79.block318⟩⟩
                · exact ⟨5202832822720233745441,5827172761446661794893,by decide,by omega,by omega,⟨Certificate79.block319⟩⟩
              · by_cases h320 : n≤6526433492820261210281
                · exact ⟨5827172761446661794894,6526433492820261210281,by decide,by omega,by omega,⟨Certificate80.block320⟩⟩
                · exact ⟨6526433492820261210282,7309605511958692555515,by decide,by omega,by omega,⟨Certificate80.block321⟩⟩
      · by_cases h344 : n≤99062312253227142902309
        · by_cases h333 : n≤28478047589580113679991
          · by_cases h327 : n≤14427865179250073563221
            · by_cases h324 : n≤10269469452705102014636
              · by_cases h323 : n≤9169169154200983941639
                · by_cases h322 : n≤8186758173393735662177
                  · exact ⟨7309605511958692555516,8186758173393735662177,by decide,by omega,by omega,⟨Certificate80.block322⟩⟩
                  · exact ⟨8186758173393735662178,9169169154200983941639,by decide,by omega,by omega,⟨Certificate80.block323⟩⟩
                · exact ⟨9169169154200983941640,10269469452705102014636,by decide,by omega,by omega,⟨Certificate81.block324⟩⟩
              · by_cases h326 : n≤12882022481473279967161
                · by_cases h325 : n≤11501805787029714256393
                  · exact ⟨10269469452705102014637,11501805787029714256393,by decide,by omega,by omega,⟨Certificate81.block325⟩⟩
                  · exact ⟨11501805787029714256394,12882022481473279967161,by decide,by omega,by omega,⟨Certificate81.block326⟩⟩
                · exact ⟨12882022481473279967162,14427865179250073563221,by decide,by omega,by omega,⟨Certificate81.block327⟩⟩
            · by_cases h330 : n≤20270111770553447351031
              · by_cases h329 : n≤18098314080851292277706
                · by_cases h328 : n≤16159209000760082390808
                  · exact ⟨14427865179250073563222,16159209000760082390808,by decide,by omega,by omega,⟨Certificate82.block328⟩⟩
                  · exact ⟨16159209000760082390809,18098314080851292277706,by decide,by omega,by omega,⟨Certificate82.block329⟩⟩
                · exact ⟨18098314080851292277707,20270111770553447351031,by decide,by omega,by omega,⟨Certificate82.block330⟩⟩
              · by_cases h332 : n≤25426828204982244357134
                · by_cases h331 : n≤22702525183019861033155
                  · exact ⟨20270111770553447351032,22702525183019861033155,by decide,by omega,by omega,⟨Certificate82.block331⟩⟩
                  · exact ⟨22702525183019861033156,25426828204982244357134,by decide,by omega,by omega,⟨Certificate83.block332⟩⟩
                · exact ⟨25426828204982244357135,28478047589580113679991,by decide,by omega,by omega,⟨Certificate83.block333⟩⟩
          · by_cases h339 : n≤56210616362062758762934
            · by_cases h336 : n≤40009606443933609952206
              · by_cases h335 : n≤35722862896369294600183
                · by_cases h334 : n≤31895413300329727321591
                  · exact ⟨28478047589580113679992,31895413300329727321591,by decide,by omega,by omega,⟨Certificate83.block334⟩⟩
                  · exact ⟨31895413300329727321592,35722862896369294600183,by decide,by omega,by omega,⟨Certificate83.block335⟩⟩
                · exact ⟨35722862896369294600184,40009606443933609952206,by decide,by omega,by omega,⟨Certificate84.block336⟩⟩
              · by_cases h338 : n≤50188050323270320324048
                · by_cases h337 : n≤44810759217205643146471
                  · exact ⟨40009606443933609952207,44810759217205643146471,by decide,by omega,by omega,⟨Certificate84.block337⟩⟩
                  · exact ⟨44810759217205643146472,50188050323270320324048,by decide,by omega,by omega,⟨Certificate84.block338⟩⟩
                · exact ⟨50188050323270320324049,56210616362062758762934,by decide,by omega,by omega,⟨Certificate84.block339⟩⟩
            · by_cases h342 : n≤78971868824320107543294
              · by_cases h341 : n≤70510597164571524592226
                · by_cases h340 : n≤62955890325510289814487
                  · exact ⟨56210616362062758762935,62955890325510289814487,by decide,by omega,by omega,⟨Certificate85.block340⟩⟩
                  · exact ⟨62955890325510289814488,70510597164571524592226,by decide,by omega,by omega,⟨Certificate85.block341⟩⟩
                · exact ⟨70510597164571524592227,78971868824320107543294,by decide,by omega,by omega,⟨Certificate85.block342⟩⟩
              · by_cases h343 : n≤88448493083238520448490
                · exact ⟨78971868824320107543295,88448493083238520448490,by decide,by omega,by omega,⟨Certificate85.block343⟩⟩
                · exact ⟨88448493083238520448491,99062312253227142902309,by decide,by omega,by omega,⟨Certificate86.block344⟩⟩
        · by_cases h356 : n≤385944390304765077913784
          · by_cases h350 : n≤195531439172200664572915
            · by_cases h347 : n≤139175416229301903423458
              · by_cases h346 : n≤124263764490448128056658
                · by_cases h345 : n≤110949789723614400050587
                  · exact ⟨99062312253227142902310,110949789723614400050587,by decide,by omega,by omega,⟨Certificate86.block345⟩⟩
                  · exact ⟨110949789723614400050588,124263764490448128056658,by decide,by omega,by omega,⟨Certificate86.block346⟩⟩
                · exact ⟨124263764490448128056659,139175416229301903423458,by decide,by omega,by omega,⟨Certificate86.block347⟩⟩
              · by_cases h349 : n≤174581642118036307654388
                · by_cases h348 : n≤155876466176818131834274
                  · exact ⟨139175416229301903423459,155876466176818131834274,by decide,by omega,by omega,⟨Certificate87.block348⟩⟩
                  · exact ⟨155876466176818131834275,174581642118036307654388,by decide,by omega,by omega,⟨Certificate87.block349⟩⟩
                · exact ⟨174581642118036307654389,195531439172200664572915,by decide,by omega,by omega,⟨Certificate87.block350⟩⟩
            · by_cases h353 : n≤274707593773321535277097
              · by_cases h352 : n≤245274637297608513640265
                · by_cases h351 : n≤218995211872864744321665
                  · exact ⟨195531439172200664572916,218995211872864744321665,by decide,by omega,by omega,⟨Certificate87.block351⟩⟩
                  · exact ⟨218995211872864744321666,245274637297608513640265,by decide,by omega,by omega,⟨Certificate88.block352⟩⟩
                · exact ⟨245274637297608513640266,274707593773321535277097,by decide,by omega,by omega,⟨Certificate88.block353⟩⟩
              · by_cases h355 : n≤344593205629254533851592
                · by_cases h354 : n≤307672505026120119510349
                  · exact ⟨274707593773321535277098,307672505026120119510349,by decide,by omega,by omega,⟨Certificate88.block354⟩⟩
                  · exact ⟨307672505026120119510350,344593205629254533851592,by decide,by omega,by omega,⟨Certificate88.block355⟩⟩
                · exact ⟨344593205629254533851593,385944390304765077913784,by decide,by omega,by omega,⟨Certificate89.block356⟩⟩
          · by_cases h362 : n≤761785792803053142198102
            · by_cases h359 : n≤542224080382092991383259
              · by_cases h358 : n≤484128643198297313735052
                · by_cases h357 : n≤432257717141336887263439
                  · exact ⟨385944390304765077913785,432257717141336887263439,by decide,by omega,by omega,⟨Certificate89.block357⟩⟩
                  · exact ⟨432257717141336887263440,484128643198297313735052,by decide,by omega,by omega,⟨Certificate89.block358⟩⟩
                · exact ⟨484128643198297313735053,542224080382092991383259,by decide,by omega,by omega,⟨Certificate89.block359⟩⟩
              · by_cases h361 : n≤680165886431297448391162
                · by_cases h360 : n≤607290970027944150349251
                  · exact ⟨542224080382092991383260,607290970027944150349251,by decide,by omega,by omega,⟨Certificate90.block360⟩⟩
                  · exact ⟨607290970027944150349252,680165886431297448391162,by decide,by omega,by omega,⟨Certificate90.block361⟩⟩
                · exact ⟨680165886431297448391163,761785792803053142198102,by decide,by omega,by omega,⟨Certificate90.block362⟩⟩
            · by_cases h365 : n≤1070254190311207844962098
              · by_cases h364 : n≤955584098492149861573301
                · by_cases h363 : n≤853200087939419519261875
                  · exact ⟨761785792803053142198103,853200087939419519261875,by decide,by omega,by omega,⟨Certificate90.block363⟩⟩
                  · exact ⟨853200087939419519261876,955584098492149861573301,by decide,by omega,by omega,⟨Certificate91.block364⟩⟩
                · exact ⟨955584098492149861573302,1070254190311207844962098,by decide,by omega,by omega,⟨Certificate91.block365⟩⟩
              · by_cases h366 : n≤1198684693148552786357550
                · exact ⟨1070254190311207844962099,1198684693148552786357550,by decide,by omega,by omega,⟨Certificate91.block366⟩⟩
                · exact ⟨1198684693148552786357551,1208925819614629174706175,by decide,by omega,by omega,⟨Certificate91.block367⟩⟩

end TaylorGalois.Primes.HalfTwin
