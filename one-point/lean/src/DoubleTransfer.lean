import SimultaneousView
/-! A neutral transfer followed by a prescribed displacement and a second return to the neutral label removes both unknown masks. No representation of the original marks is assumed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set Tape} {W : Dates} {D : Set Hue}
variable {c d e : Hue × Hue} {O : Set Tape}
variable {R : Tag → Hue → Prop}

theorem transfer_all (b : tapeWorks A K) (a : sharedRuns A R) :
    ∃ (v : Tag) (d : Hue × Hue), present K v d ∧
      ∀ u h, R u h → ∀ c, present K u c → present K v (d+c+(0,h)) := by
  choose L F l m using transferred_view b a
  let V := fun n => (L n,F n)
  obtain ⟨z,_,φ,s,w⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (V n))
  refine ⟨z.1,z.2,to_plan b.2.1 s ((stream_cont.comp dress_cont).continuousAt.tendsto.comp w)
    (fun i => l (φ i)),fun u h e c p => ?_⟩
  let G := fun q : Tag × Hue × Hue => (q.1,q.2+c+(0,h))
  have a₀ : Continuous G := continuous_fst.prod_mk
    ((continuous_snd.add continuous_const).add continuous_const)
  exact to_plan b.2.1 s (((stream_cont.comp dress_cont).comp a₀).continuousAt.tendsto.comp w)
    (fun i => m (φ i) u h e c p)

theorem neutral_runs (A : Bank) : sharedRuns A (fun _ h => h = 0) := by
  intro n m
  refine ⟨p m*1,fun i b u h z => ?_⟩
  have w := b.trans (grows _)
  rw [neutral u w,neutral _ w,z,plain]

def displaced (A : Bank) (u : Tag) (h : Hue) :=
  sharedRuns A (fun v g => v = u ∧ g = h)

theorem offset_twice (c : Hue × Hue) : c+c = 0 := by
  have x (y : Hue) : y+y = 0 :=
    funext fun i => (by decide : ∀ a : Digit, a+a=0) (y i)
  exact Prod.ext (x c.1) (x c.2)

theorem cancel_transfers (d e : Hue × Hue) (h : Hue) :
    d+(e+(d+e)+(0,h))+(0,(0:Hue)) = (0,h) := by
  change _ + (0 : Hue × Hue) = _
  rw [add_zero,←add_assoc,←add_assoc,offset_twice,zero_add]

theorem fixed_section (b : tapeWorks A K) :
    ∃ (B : Bank) (s : Word) (z : Hue) (i : ℕ), certified B s i ∧
      ∀ h, displaced A (lit B s z) h → present K (lit B s z) (0,h) := by
  obtain ⟨v,d,p,q⟩ := transfer_all b (neutral_runs A)
  obtain ⟨l,i,a⟩ := selected_tag b p
  rcases v with ⟨x,B,s,z⟩
  change x = true at l
  subst x
  refine ⟨B,s,z,i,a,fun h t => ?_⟩
  obtain ⟨u,e,l',m⟩ := transfer_all b t
  have r := q u 0 rfl e l'
  change present K (lit B s z) (d+e+0) at r
  rw [add_zero] at r
  have f := m _ h ⟨rfl,rfl⟩ _ r
  have w := q u 0 rfl _ f
  rw [cancel_transfers] at w
  exact w
end
end Lens

#print axioms Lens.transfer_all
#print axioms Lens.neutral_runs
#print axioms Lens.offset_twice
#print axioms Lens.cancel_transfers
#print axioms Lens.fixed_section
