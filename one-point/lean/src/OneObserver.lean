import JoinedTails
/-! One unshifted observer can identify all open closures in an infinite minimal shift. Its unfiltered dates answer is affirmative for every nonempty open question. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Blue.Signal

theorem after_meeting {X : Type} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    {T : X → X} (c : Continuous T) (m : Minimal T) {x y : X} {d : ℕ}
    (h : T^[d] y = T^[d] x) : Chorus.carries T x {y} := by
  refine ⟨isClosed_singleton,singleton_nonempty _,fun U o b => ?_⟩
  obtain ⟨k,a⟩ := bounded m c y o ⟨y,b (mem_singleton _)⟩
  refine ⟨d+k,fun n => ?_⟩
  obtain ⟨t,u,v,w,f⟩ := a (n+d)
  have g : T^[t] y = T^[t] x := by
    rw [show t = t-d+d by omega,iterate_add_apply,iterate_add_apply,h]
  exact ⟨t,by omega,by omega,w,g ▸ f,by rintro _ rfl;exact f⟩

theorem common_minimal : Minimal advanceJoined := Orbit.minimal common_uniform
theorem common_cont : Continuous advanceJoined := Orbit.cont _

theorem joined_many : Dense {y | Chorus.carries advanceJoined joinedStart {y}} := by
  apply dense_tails.mono
  rintro y ⟨t,b⟩
  exact after_meeting common_cont common_minimal b

theorem different_joined : ∃ z : Joined, z ≠ joinedStart := by
  obtain ⟨t,w⟩ := inside_tape (show unitBit true ∈ stockpile 0 from Or.inr rfl)
  refine ⟨advanceJoined^[t] joinedStart,fun e => ?_⟩
  have b := congrArg (fun v : Joined => v.val 0) e
  dsimp only at b
  rw [Orbit.evaluate] at b
  have q : commonTape (t+0) = true := w 0 (by decide)
  have f : commonTape (t+0) = false := b
  exact Bool.noConfusion (f.symm.trans q)

theorem common_infinite : Infinite Joined := by
  constructor
  intro f
  letI := f
  have s : Surjective advanceJoined := by
    intro x
    obtain ⟨y,_,u⟩ := power_onto common_cont common_minimal (show 0 < 1 by decide)
      (power_start advanceJoined x 1)
    exact ⟨_,u⟩
  have d : Dense ({joinedStart} : Set Joined) := by
    apply dense_tails.mono
    rintro y ⟨t,b⟩
    exact (Finite.injective_iff_surjective.mpr s).iterate t b
  obtain ⟨z,q⟩ := different_joined
  have e := d z
  rw [isClosed_singleton.closure_eq] at e
  exact q e

theorem single_observer : Infinite Joined ∧ Minimal advanceJoined ∧
    identifies advanceJoined {joinedStart} ∧
    ∀ U, IsOpen U → U.Nonempty → Diary advanceJoined joinedStart U ∈ central ∧
      finiteTest advanceJoined joinedStart U 0 := by
  refine ⟨common_infinite,common_minimal,one_observer common_cont joined_many,fun U o g => ?_⟩
  obtain ⟨y,l,h⟩ := dense_iff_inter_open.mp joined_many _ o g
  exact ⟨Chorus.enough common_cont o ⟨{y},singleton_subset_iff.mpr l,h⟩,
    one_iff.mpr ⟨y,l,h⟩⟩
end
end Lens

#print axioms Lens.after_meeting
#print axioms Lens.common_minimal
#print axioms Lens.common_cont
#print axioms Lens.joined_many
#print axioms Lens.different_joined
#print axioms Lens.common_infinite
#print axioms Lens.single_observer
