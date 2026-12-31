import ForcedColours
/-! Every cluster value of the late requests supplies a long displacement. A discrepancy in any one bank address forces all colours. -/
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

theorem late_forced (e : ∀ n m, ∃ l ≥ m,
    take n (z-request (lit B s z) l) = take n g) : g ∈ requiredColours A B s z := by
  intro n m
  obtain ⟨l,b,c⟩ := e n m
  refine ⟨p l*3,fun i q u h w => ?_⟩
  obtain ⟨rfl,rfl⟩ := w
  have d := (q.trans_le b).trans (grows _)
  rw [signal _ d,signal _ d,request_dark,plain]
  exact preserve rfl (by rw [map_sub,←c,map_sub,sub_sub_cancel])

theorem track_requests (A B : Bank) (s : Word) (z : Hue) :
    withinRequest B s z (requiredColours A B s z) := by
  intro n
  by_contra! e
  choose l w h using e
  let G := fun i => z - request (lit B s z) (l i)
  obtain ⟨g,_,φ,o,v⟩ := isCompact_univ.tendsto_subseq (fun i => mem_univ (G i))
  have r (k m : ℕ) : ∃ i ≥ m, take k (G (φ i)) = take k g := by
    have b := (take_cont k).continuousAt.tendsto.comp v
    obtain ⟨i,a,c⟩ := ((eventually_ge_atTop m).and
      (b.eventually ((isOpen_discrete {take k g}).mem_nhds (mem_singleton _)))).exists
    exact ⟨i,a,c⟩
  have d : g ∈ requiredColours A B s z := by
    apply late_forced
    intro k m
    obtain ⟨i,a,c⟩ := r k m
    exact ⟨l (φ i),a.trans ((o.id_le i).trans (w _)),c⟩
  obtain ⟨i,_,f⟩ := r n 0
  exact h (φ i) g d f

theorem other_bank (w : B ≠ A) (s : Word) (z : Hue) :
    requiredColours A B s z = univ := by
  have e : ∃ i a b, B i a b ≠ A i a b := by
    by_contra! q
    exact w (funext fun i => funext fun a => funext fun b => q i a b)
  obtain ⟨i,a,b,q⟩ := e
  apply eq_univ_of_forall
  intro g n m
  obtain ⟨j,u⟩ := sampled n (z-g)
  obtain ⟨k,r,p',l,y,t⟩ := later i a b j m
  refine ⟨whenCheck k,fun x c v h d => ?_⟩
  obtain ⟨rfl,rfl⟩ := d
  have f := (c.trans_le r).trans (grows _)
  rw [test_bit _ f,test_bit _ f,turn_twice,zero_add]
  apply preserve rfl
  simp only [probe,address,lit,dark,p',l,y,t,map_add]
  cases l₁ : B i a b <;> cases l₂ : A i a b
  · exact (q (l₁.trans l₂.symm)).elim
  · simp only [Bool.false_eq_true,if_false,if_true,map_zero,u]
    exact (congrArg Prod.fst (offset_twice (z-g,0)) |> congrArg (take n) |>.trans (map_zero _)).symm.trans
      (map_add _ _ _)
  · simp [u]
  · exact (q (l₁.trans l₂.symm)).elim
end
end Lens

#print axioms Lens.late_forced
#print axioms Lens.track_requests
#print axioms Lens.other_bank
