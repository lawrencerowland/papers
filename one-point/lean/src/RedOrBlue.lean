import Sporadic
/-! Every positive case of the unanimous programme admits a comparison within the very same binary subshift, with differences eventually confined to all the period grids. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {E : Shade → Set P}

theorem same_answer {d : Frame} (q : resolved n V) (w : take n z = take n x) :
    (clear (turn 0 (z-x) d) ∧ (turn 0 (z-x) d).2.2 ∈ V) ↔ clear d ∧ d.2.2 ∈ V := by
  have e : take n (d.2.2 + (z-x)) = take n d.2.2 := by rw [map_add,map_sub,w,sub_self,add_zero]
  simp only [clear,turn,add_zero]
  exact and_congr_right fun _ => ⟨q e,q e.symm⟩

theorem visibly_same (h : certified A s i) (q : resolved n V) (e : ask i = {c | take n c = take n z})
    (t : ℕ) (l : 0 < t) (a : t ∉ holes (lit A s z)) :
    flashes V (start A) t = flashes V (init (lit A s z)) t := by
  have d : z ∈ ask i := by rw [e];exact rfl
  obtain ⟨x,b,r⟩ := transmit h d l a
  rw [e] at b
  apply Bool.eq_iff_iff.mpr
  rw [start,flashes_at,flashes_at,r]
  exact (same_answer q (Eq.symm b)).symm

theorem companion {b : Prop} (a : codes A b) (b' : b) (o : IsClopen V) (v : V.Nonempty) :
    ∃ y ∈ words V, y 0 = true ∧ confined (differences (flashes V (start A)) y) := by
  obtain ⟨z,d⟩ := v
  obtain ⟨i,n,q,e⟩ := small_chart o z
  have p' : (ask i).Nonempty := ⟨z,by rw [e];exact rfl⟩
  obtain ⟨s,h⟩ := code_exists ((a i).mpr (Or.inr ⟨p',b'⟩))
  refine ⟨_,mem_range_self (init (lit A s z)),?_,?_⟩
  · rw [flashes_at,at_zero]
    exact ⟨⟨rfl,rfl⟩,d⟩
  · intro m
    obtain ⟨N,p⟩ := late_hole h z m
    refine ⟨N+1,fun t l y => p _ (by omega) ?_⟩
    exact by_contra fun r => y (visibly_same h q e t (by omega) r)

def reaches (B : Set Word) (I : Dates → Prop) (x : Word) :=
  ∃ y ∈ B, y 0 = true ∧ I (differences x y)

def intermediate (I : Dates → Prop) := (∀ D, confined D → I D) ∧ (∀ D, I D → ¬PS D)

theorem detects {I : Dates → Prop} {b : Prop} (q : intermediate I) (a : codes A b)
    (o : IsClopen V) (v : V.Nonempty) (r : V ≠ univ) :
    reaches (words V) I (flashes V (start A)) ↔ b := by
  constructor
  · rintro ⟨_,⟨y,rfl⟩,w,m⟩
    exact (all_or_none a o v r).mp ((filter_word _ _).mp
      (comparison (uniform o y) w (q.2 _ m)))
  · intro h
    obtain ⟨y,p',u,w⟩ := companion a h o v
    exact ⟨y,p',u,q.1 _ w⟩

theorem gaps_between : intermediate farApart :=
  ⟨fun _ => separated,fun _ => small⟩

theorem sp_between : intermediate (fun D => ¬PS D) :=
  ⟨fun _ h => small (separated h),fun _ h => h⟩

end
end Lens

#print axioms Lens.same_answer
#print axioms Lens.visibly_same
#print axioms Lens.companion
#print axioms Lens.detects
#print axioms Lens.gaps_between
#print axioms Lens.sp_between
