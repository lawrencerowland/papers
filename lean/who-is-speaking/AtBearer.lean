import WhoseRoom

/- To be true at the bearer the sentence is allowed only one initial
   person in the repair argument. This charges one extra occurrence. -/
namespace Cell
open Plan Preimage TheoremIV
variable {m e h k : Nat} {r u : Table (Sign m)} {s t : Sign m} {q d : Phrase}
variable {a b p : Nat} {d : Phrase}

theorem sameCensus (em : EM) (m a b p t : Nat) :
    synonymous (census m p b a) (census m t b a) := by
  apply agreeAll em (censusPrice _ _ _ _).1 (censusPrice _ _ _ _).1
  intro r s l v
  constructor
  · intro y
    have g := (censusBearer l v _ _ _ y).2
    exact (censusReads em l g _ _ _ v).mpr ((censusReads em l g _ _ _ v).mp y)
  · intro y
    have g := (censusBearer l v _ _ _ y).2
    exact (censusReads em l g _ _ _ v).mpr ((censusReads em l g _ _ _ v).mp y)

theorem askBearer (em : EM) (w : synonymous d (census m 0 b (a+1)))
    (x : uses m d) :
    synonymous (.both (paint m 0 m) (.positive d)) (requireAll m 0 b a) := by
  have y := paintName m 0
  intro D W M z V i t l
  obtain ⟨f,_,g⟩ := forcedFrame em z
  have u := acceptsHere g.2.1 i
  let Z := fun n y => V n y i
  let R := chart m (realAt M i) (record M.P i) Z
  let c := code m (record M.P i) Z
  have j : Legal R := legalChart em u.1 u.2 m Z
  have v : R.present (c t) := ⟨t,l,rfl⟩
  obtain ⟨r,p,q⟩ := j.chosen
  have eq : eval R d R.chosen ↔ eval R (census m 0 b (a+1)) R.chosen := by
    have J := w M z V i r p
    rw [f] at J
    have H := (codeTruth em g V d x i r p).symm.trans
      (J.trans (codeTruth em g V _ (censusPrice m 0 b (a+1)).1 i r p))
    change c r = R.chosen at q
    change eval R d (c r) ↔ eval R (census m 0 b (a+1)) (c r) at H
    rw [q] at H
    exact H
  rw [f]
  refine (codeTruth em g V (.both (paint m 0 m) (.positive d)) ⟨y.1,x⟩ i t l).trans
    (Iff.trans ?_ (codeTruth em g V _ (accounts m 0 b a).1 i t l).symm)
  change (eval R (paint m 0 m) (c t) ∧ eval R d R.chosen) ↔ _
  rw [eq,y.2 R j,listMeaning em j 0 b a _ v]
  constructor
  · rintro ⟨T,B⟩
    have Y := (censusBearer j j.chosen 0 b (a+1) B).2
    have A := ((censusReads em j Y 0 b (a+1) j.chosen).mp B).2
    exact ⟨Y,T,fun n e => A n (Nat.lt_succ_of_le e)⟩
  · rintro ⟨Y,T,A⟩
    exact ⟨T,(censusReads em j Y 0 b (a+1) j.chosen).mpr
      ⟨rfl,fun n e => A n (Nat.le_of_lt_succ e)⟩⟩

theorem bearerEss (em : EM) (n : a < 2^m) (u : b ≤ a+1) (v : fits m e h k d)
    (w : synonymous d (census m 0 b (a+1))) : b ≤ h := by
  obtain ⟨j,y,c⟩ := paintPlain 0 m (Nat.le_refl (m:Nat))
  rw [sumCost,c,Nat.add_zero] at y
  apply requiredEss em n u (e:=e) (k:=k+1)
  refine ⟨.both (paint m 0 m) (.positive d),⟨⟨⟨j,v.1.1⟩,?_,?_⟩,?_⟩,askBearer em w v.1.1⟩
  · rw [exCost,y,Nat.zero_add]; exact v.1.2.1
  · rw [essCost,c,Nat.zero_add]; exact v.1.2.2
  · rw [depth,paintDepth,depth]
    exact Nat.max_le.mpr ⟨Nat.zero_le _,Nat.succ_le_succ v.2⟩

end Cell

#print axioms Cell.sameCensus
#print axioms Cell.askBearer
#print axioms Cell.bearerEss
