import Classification.Decimal.PairCycle.Sync.Initial
import Classification.Decimal.PairCycle.Sync.SeedSound
import Classification.Decimal.PairCycle.Sync.SeedPart1
import Classification.Decimal.PairCycle.Sync.SeedPart2
import Classification.Decimal.PairCycle.Sync.SeedPart3
import Classification.Decimal.PairCycle.Sync.SeedPart4

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (finish)

attribute [local irreducible] run starts finish

theorem joinRun {m n t : Nat} {xs ys zs : List Nat} (a : run m t xs=ys)
    (b : run n (t-m) ys=zs) : run (m+n) t xs=zs := by
  rw [runAdd,a];exact b

theorem checked : run 4101 10950 starts=[14993] :=
  joinRun (m:=6) (n:=4095) (t:=10950) at10944
    (joinRun (m:=14) (n:=4081) (t:=10944) at10930
    (joinRun (m:=30) (n:=4051) (t:=10930) at10900
    (joinRun (m:=100) (n:=3951) (t:=10900) at10800
    (joinRun (m:=128) (n:=3823) (t:=10800) at10672
    (joinRun (m:=128) (n:=3695) (t:=10672) at10544
    (joinRun (m:=44) (n:=3651) (t:=10544) at10500
    (joinRun (m:=128) (n:=3523) (t:=10500) at10372
    (joinRun (m:=128) (n:=3395) (t:=10372) at10244
    (joinRun (m:=128) (n:=3267) (t:=10244) at10116
    (joinRun (m:=116) (n:=3151) (t:=10116) at10000
    (joinRun (m:=128) (n:=3023) (t:=10000) at9872
    (joinRun (m:=128) (n:=2895) (t:=9872) at9744
    (joinRun (m:=128) (n:=2767) (t:=9744) at9616
    (joinRun (m:=128) (n:=2639) (t:=9616) at9488
    (joinRun (m:=128) (n:=2511) (t:=9488) at9360
    (joinRun (m:=128) (n:=2383) (t:=9360) at9232
    (joinRun (m:=128) (n:=2255) (t:=9232) at9104
    (joinRun (m:=128) (n:=2127) (t:=9104) at8976
    (joinRun (m:=128) (n:=1999) (t:=8976) at8848
    (joinRun (m:=128) (n:=1871) (t:=8848) at8720
    (joinRun (m:=128) (n:=1743) (t:=8720) at8592
    (joinRun (m:=92) (n:=1651) (t:=8592) at8500
    (joinRun (m:=128) (n:=1523) (t:=8500) at8372
    (joinRun (m:=128) (n:=1395) (t:=8372) at8244
    (joinRun (m:=128) (n:=1267) (t:=8244) at8116
    (joinRun (m:=128) (n:=1139) (t:=8116) at7988
    (joinRun (m:=128) (n:=1011) (t:=7988) at7860
    (joinRun (m:=128) (n:=883) (t:=7860) at7732
    (joinRun (m:=128) (n:=755) (t:=7732) at7604
    (joinRun (m:=128) (n:=627) (t:=7604) at7476
    (joinRun (m:=128) (n:=499) (t:=7476) at7348
    (joinRun (m:=128) (n:=371) (t:=7348) at7220
    (joinRun (m:=128) (n:=243) (t:=7220) at7092
    (joinRun (m:=128) (n:=115) (t:=7092) at6964
    (at6849)))))))))))))))))))))))))))))))))))

theorem seed : PairCycle.Sort.Sync 9998 0 := by
  refine ⟨finish 9998 0 6849 9993,?_⟩
  intro y lo hi ph
  obtain ⟨z,l,u,g,e⟩ := seedInput lo hi ph
  exact e.trans (seedSound checked l u g)

end Classification.Decimal.PairCycle.Sync
