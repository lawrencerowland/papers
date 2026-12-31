import ThinChecks
/-! A successful clique supplies a single auxiliary uniformly recurrent lamp. Its discarded flashes lie in a non-piecewise-syndetic set. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
variable {W : Dates} {R : Set (Chips n)}

theorem transmit_on (v : certified A s i) (e : z ∈ challenge i) (p' : 0 < t)
    (l : t ∉ holes (lit A s z)) :
    ∃ c ∈ challenge i, reel (lit A s z) t = turn 0 (z-c) (reel (dark A) t) := by
  have y : z - z = 0 := sub_self _
  obtain ⟨k,_,a,b,d,h|h|h|⟨_,h⟩⟩ := date (m:=0) p'
  · exact ⟨z,e,by rw [h,h,y,plain]⟩
  · have w : check (lit A s z) k (rank t) = 0 := by_contra fun q => l ⟨p',k,a,b,q⟩
    exact ⟨z,e,by rw [h,h,w,check_dark,y,Pi.zero_apply,plain,plain]⟩
  · refine ⟨_,use_chart v.1 e A k,?_⟩
    rw [h,h,request_dark,plain,sub_sub_cancel]
  · exact ⟨z,e,by rw [h,h,probe_lit,y,plain]⟩

theorem transmit (v : certified A s i) (e : z ∈ ask i) (p' : 0 < t)
    (l : t ∉ holes (lit A s z)) :
    ∃ c ∈ ask i, reel (lit A s z) t = turn 0 (z-c) (reel (dark A) t) := by
  have w := transmit_on v (included i e) p' l
  rw [usual (show (ask i).Nonempty from ⟨_,e⟩)] at w
  exact w

theorem pass_at (v : certified A s i) (e : z ∈ ask i) (p' : 0 < t)
    (l : t ∉ holes (lit A s z)) (o : resolved n (ask i))
    (q : clear (reel (lit A s z) t)) (b : take n (reel (lit A s z) t).2.2 = take n z) :
    t ∈ diary A (ask i) := by
  obtain ⟨c,a,h⟩ := transmit v e p' l
  rw [h] at q b
  rw [entry]
  refine ⟨p',by simpa [clear,turn] using q,o ?_ a⟩
  simp only [turn,map_add,map_sub] at b
  symm
  apply add_right_cancel (b:=take n z-take n c)
  rw [b]
  abel

theorem path_works (v : certified A s i) (e : (ask i).Nonempty) : yes A (ask i) := by
  obtain ⟨z,h⟩ := e
  obtain ⟨n,o⟩ := resolution (clopen i)
  let C := {c : Hue | take n c = take n z}
  have b : IsOpen C := (isOpen_discrete ({take n z} : Set (Chips n))).preimage (take_cont n)
  let y := init (lit A s z)
  have r := (from_system step_cont minimal y (filter_open b)).delete (sparse v z)
  obtain ⟨w,a,u,t⟩ := r.keep 0
  have z' : w 0 = true := by
    apply (t 0 le_rfl).mpr
    refine ⟨?_,zero_safe _⟩
    change step^[0] (init (lit A s z)) ∈ filterBy C
    rw [prompted,at_zero]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  apply binary.mpr
  refine ⟨w,a,z',fun j p' m => ?_⟩
  obtain ⟨d,l⟩ := u j m
  have f := (prompted (lit A s z) j C).mp d
  exact pass_at v h p' l o f.1 f.2

theorem clique_works (e : (ask i).Nonempty) (v : HasClique (A i)) : yes A (ask i) := by
  obtain ⟨s,h⟩ := code_exists v
  exact path_works h e

end
end Lens

#print axioms Lens.transmit_on
#print axioms Lens.transmit
#print axioms Lens.pass_at
#print axioms Lens.path_works
#print axioms Lens.clique_works
