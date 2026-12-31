import AllTargets
/-! Two continuous readings of the existing screen. One records the variable settings. The other one is used for the original targets. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open MeasureTheory
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {j : P → Baire}
variable {R : Set (P × (ℕ → X))} {c : Hue → X} {q : P}
variable [Layout] {u : P → Tape} {K : Set Tape} {V : Set Hue} {y : ℕ → X}

def leftTrack (x : Hue) : Hue := fun n => x (Nat.pair 0 n)
def rightTrack (x : Hue) : Hue := fun n => x (Nat.pair 1 n)
def tracks (x y : Hue) : Hue :=
  fun n => if n.unpair.1 = 0 then x n.unpair.2 else if n.unpair.1 = 1 then y n.unpair.2
    else if n.unpair.1 = 2 then 1 else 0

theorem track_left (x y : Hue) : leftTrack (tracks x y) = x := by funext i;simp [leftTrack,tracks]
theorem track_right (x y : Hue) : rightTrack (tracks x y) = y := by funext i;simp [rightTrack,tracks]

theorem left_cont : Continuous leftTrack := continuous_pi fun _ => continuous_apply _
theorem right_cont : Continuous rightTrack := continuous_pi fun _ => continuous_apply _
theorem tracks_cont {f g : P → Hue} (v : Continuous f) (w : Continuous g) :
    Continuous (fun p => tracks (f p) (g p)) := by
  refine continuous_pi fun n => ?_
  unfold tracks
  split
  · exact (continuous_apply _).comp v
  · split
    · exact (continuous_apply _).comp w
    · exact continuous_const

def hiddenColours : Shade := range (fun p : Hue × Hue => tracks p.1 p.2)

theorem hidden_closed : IsClosed hiddenColours :=
  (isCompact_range (tracks_cont (continuous_fst (X:=Hue) (Y:=Hue)) continuous_snd)).isClosed

def graphOf (x : Baire) : Hue := fun n => if x n.unpair.1 = n.unpair.2 then 1 else 0
theorem graph_cont : Continuous graphOf := continuous_pi fun n =>
  (show Continuous (fun i : ℕ => if i = n.unpair.2 then (1:Digit) else 0) from
    continuous_of_discreteTopology).comp (continuous_apply n.unpair.1)

theorem graph_inj : Injective graphOf := by
  intro x y h
  funext n
  by_contra b
  have := congrFun h (Nat.pair n (y n))
  simp [graphOf,b] at this

def decoded (c : Hue → X) (y : Tape) := c (rightTrack (screen y))
def identityOf (y : Tape) := leftTrack (screen y)
def readTarget (c : Hue → X) (D : Set X) := torch ∩ decoded c ⁻¹' D

theorem decode_cont (h : Continuous c) : Continuous (decoded c) :=
  h.comp (right_cont.comp screen_cont)

def attach (j : P → Baire) (p : P × Album) : P × Album :=
  (p.1,tracks (graphOf (j p.1)) ∘ p.2)

theorem attach_cont (v : Continuous j) : Continuous (attach j) :=
  continuous_fst.prod_mk (continuous_pi fun _ =>
    tracks_cont (graph_cont.comp (v.comp continuous_fst)) ((continuous_apply _).comp continuous_snd))
end
end Lens

#print axioms Lens.track_left
#print axioms Lens.track_right
#print axioms Lens.left_cont
#print axioms Lens.right_cont
#print axioms Lens.tracks_cont
#print axioms Lens.hidden_closed
#print axioms Lens.graph_cont
#print axioms Lens.graph_inj
#print axioms Lens.decode_cont
#print axioms Lens.attach_cont
