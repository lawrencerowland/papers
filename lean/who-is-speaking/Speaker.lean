import Standing

/- The initial subject is marked throughout a single evaluation.
   This is a restriction on valuations at a point. It is weaker than
   adding a binder that can store new subjects during evaluation. -/
namespace Speaker
open Plan Preimage TheoremIV Cell

theorem namedTest (em : EM) {D W : Type} {M : Model D W} (law : six M)
    (V : Nat → Property D W) (x : D) (w : W) (S F : Phrase)
    (name : ∀ y, M.E y w → (interpret M V S y w ↔ y = x))
    (present : M.E x w) (no : ¬interpret M V F x w) :
    interpret M V (.oppositeOf (.essence (either S F))) x w ↔
    interpret M V (.existsNow F) x w := by
  have loc (Z : Property D W) : Ess M Z x w ↔
      Z x w ∧ ∀ y, M.E y w → Z y w → y = x := by
    rw [(forcedFrame em law).1]
    exact hereEss
  change ¬Ess M (interpret M V (either S F)) x w ↔ ∃ y, M.E y w ∧ interpret M V F y w
  rw [loc]
  constructor
  · intro h
    apply em.dne
    intro empty
    refine h ⟨fun t => t.1 ((name x present).mpr rfl),?_⟩
    intro y z f
    apply em.dne
    intro other
    exact f ⟨fun v => other ((name y z).mp v),fun v => empty ⟨y,z,v⟩⟩
  · rintro ⟨y,z,v⟩ t
    have same := t.2 y z (fun k => k.2 v)
    exact no (same ▸ v)

def markedSame (i : Nat) (p q : Phrase) :=
  ∀ (D W : Type) (M : Model D W) (V : Nat → Property D W) (x : D) (w : W),
    six M → M.E x w → (∀ y, M.E y w → (V i y w ↔ y = x)) →
    (interpret M V p x w ↔ interpret M V q x w)

def namedJo : Phrase :=
  .both (requireAll 1 0 2 0) (.oppositeOf (.essence (either (.atom 1) (need 1 2 1))))

theorem namedWords (em : EM) : markedSame 1 namedJo (requireAll 1 1 2 1) := by
  intro D W M V x w law present name
  let L := interpret M V (requireAll 1 0 2 0) x w
  have sep (p : L) : ¬interpret M V (need 1 2 1) x w := by
    intro f
    exact p.2.1.2 f.1.2
  have use (p : L) := namedTest em law V x w (.atom 1) (need 1 2 1) name present (sep p)
  exact ⟨fun t => ⟨t.1,(use t.1).mp t.2⟩,fun t => ⟨t.1,(use t.1).mpr t.2⟩⟩

theorem namedBill : exCost namedJo = 0 ∧ essCost namedJo = 3 ∧ depth namedJo = 2 := by
  decide

/- Naming the initial subject survives restriction to any subroom
   containing that subject. The total cost bound still applies. -/
theorem markedBound (em : EM) {p q : Phrase} {m N : Nat} (a : uses m q)
    (z : short N q) (same : markedSame m p q) : short (exCost p + essCost p + 2) q := by
  rw [← sumCost]
  obtain ⟨D,I,A,P,Z,i,x,l,_,h,e,v,b,_⟩ := z
  let M := here A P
  let V : Nat → Property D I := fun j => if j < m then Z j else fun y _ => y = x
  have nm : ∀ y, M.E y i → (V m y i ↔ y = x) := by
    intro y _
    simp [V]
  have eq : interpret M V q = interpret M Z q := by
    have f := clipMeaning M V m q
    have g := clipMeaning M Z m q
    rw [clipOld a] at f g
    rw [f,g]
    apply congrArg (fun T => interpret M T q)
    funext j
    by_cases t : j < m
    · simp [t,V]
    · simp [t]
  have y := (same D I M V x i h e nm).mpr ((congrArg (fun Y : Property D I => Y x i) eq).mpr v)
  have L := acceptsHere h.2.1
  have T := toLocal em L V i p x e
  rw [restoreHere h.2.1] at T
  obtain ⟨u,t⟩ := L i
  obtain ⟨g,s⟩ := finiteDecides em u l (u.up t b)
  obtain ⟨C,sub,c,j,d,r,k,cover⟩ := smallOutside em u t e (T.mp y) 0
  let F : Unit → SubsetOf D := fun _ => C
  let R : Unit → Family D := fun _ => record P i
  let B : Nat → Property D Unit := fun n z _ => V n z i
  have ok : Suitable F R := fun _ => ⟨u,j⟩
  have fact := (toLocal em ok B () p x c).mpr d
  have read := (same D Unit _ B x () (makeHere ok) c (fun z w => nm z (sub z w))).mp fact
  refine ⟨D,Unit,F,_,B,(),x,g::r,fun _ => ⟨x,c⟩,makeHere ok,c,read,?_,Nat.succ_le_succ k⟩
  intro z w
  rcases cover z w with f|f
  · exact List.mem_cons_of_mem _ f
  · let O : Nat → SubsetOf D := fun n z => V n z i
    have j1 := f.trans (uniqueWin em u 0 O s).symm
    have j2 : (code 0 (record P i) O z).wins :=
      j1.symm ▸ (show (code 0 (record P i) O g).wins from s)
    exact List.mem_cons.mpr (.inl (onlyOne em u j2 s))

theorem markedMinimum (em : EM) (p : Phrase) (z : markedSame 1 p (requireAll 1 1 2 1)) :
    3 ≤ exCost p + essCost p := by
  have x := exactRequest (m := 1) em 1 2 1 (by decide)
  have k := x.2 _ (markedBound em (accounts 1 1 2 1).1 x.1 z)
  exact Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ k)

theorem namedPrice (em : EM) (h : Nat) :
    (∃ p, exCost p = 0 ∧ essCost p ≤ h ∧ depth p ≤ 2 ∧
        markedSame 1 p (requireAll 1 1 2 1)) ↔ 3 ≤ h := by
  constructor
  · rintro ⟨p,v,z,_,w⟩
    have t := markedMinimum em p w
    rw [v,Nat.zero_add] at t
    exact Nat.le_trans t z
  · intro w
    exact ⟨namedJo,namedBill.1,Nat.le_trans (Nat.le_of_eq namedBill.2.1) w,
      Nat.le_of_eq namedBill.2.2,namedWords em⟩

/- One fixed target J. Compare three ways to remove its existential
   and distinguish speaking as the bearer from keeping J itself. -/
theorem fivePrices (em : EM) (h : Nat) :
    let J := requireAll 1 0 2 1
    let E := census 1 0 2 2
    ¬ expressible J 0 h 2 ∧
    (expressible E 0 h 2 ↔ 4 ≤ h) ∧
    (expressible J 0 h 3 ↔ 3 ≤ h) ∧
    ((∃ p, exCost p = 0 ∧ essCost p ≤ h ∧ depth p ≤ 2 ∧ markedSame 1 p J) ↔ 3 ≤ h) := by
  obtain ⟨_,_,_,_,_,_,j,v⟩ :=
    whereYouStand (m:=1) (a:=1) (b:=2) em (by decide) (by decide) (by decide)
  refine ⟨j h,v h,?_,?_⟩
  · rw [exactRewrite em (by decide) (by decide) (by decide),Nat.zero_add]
    exact ⟨fun s => s.2.1,fun s => ⟨Nat.le_trans (by decide : 2 ≤ 3) s,s,True.intro⟩⟩
  · have w : synonymous (requireAll 1 1 2 1) (requireAll 1 0 2 1) := methodFree em 1 1 0 2 1
    rw [← namedPrice em h]
    constructor
    · rintro ⟨p,t,z,u,g⟩
      exact ⟨p,t,z,u,fun D W M V x i a e n =>
        (g D W M V x i a e n).trans (w M a V i x e).symm⟩
    · rintro ⟨p,t,z,u,g⟩
      exact ⟨p,t,z,u,fun D W M V x i a e n =>
        (g D W M V x i a e n).trans (w M a V i x e)⟩

end Speaker

#print axioms Speaker.namedTest
#print axioms Speaker.markedSame
#print axioms Speaker.namedJo
#print axioms Speaker.namedWords
#print axioms Speaker.namedBill
#print axioms Speaker.markedBound
#print axioms Speaker.markedMinimum
#print axioms Speaker.namedPrice
#print axioms Speaker.fivePrices
