import Paper
open TheoremIV Bearer Bearer.Who Paper

-- A matching individual may depend on the accessible world.
example {D W C : Type} (M : Model D W) (q : D → W → C) (x : D) (w : W) :
    Scott M (fun X => ∀ i u j v, q i u = q j v → (X i u ↔ X j v)) x w ↔
    ∀ v, M.R w v → ∃ y, M.E y v ∧ q y v = q x w :=
  direct M q x w

example {D W C : Type} (M : Model D W) (q : D → W → C) {x : D} {w : W}
    (h : ∀ v, M.R w v → ∀ y, M.E y v → q y v = q x w → y = x) :
    Flag M q x w ↔ ∀ v, M.R w v → M.E x v ∧ q x v = q x w :=
  isolation M q h

-- The profile returns with Ben while Ada is absent.
example : Flag (Booth In) Turn Ada false ∧ (Booth In).R false true ∧ ¬ In Ada true ∧
    In Ben true ∧ Turn Ben true = Turn Ada false :=
  ⟨changingDomain.2.2.2.2.1, True.intro, changingDomain.2.2.2.2.2.1,
    changingDomain.2.2.2.2.2.2.2 true, rfl⟩
