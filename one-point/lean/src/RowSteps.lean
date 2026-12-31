import Needles
/-! Admissible instructions preserve differences on a common face and the top differing digit. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}

structure Motion (F : RowLabel → RowLabel) : Prop where
  cont : Continuous F
  same : ∀ y z : RowLabel, y.1 = z.1 → (F y).1 = (F z).1
  colour : ∀ y z : RowLabel, y.1 = z.1 →
    (F y).2.1 - (F z).2.1 = y.2.1 - z.2.1
  last : ∀ (y z : RowLabel) (k : ℕ), lastDiff k y.2.2 z.2.2 →
    lastDiff k (F y).2.2 (F z).2.2

def sends (F : RowLabel → RowLabel) :=
  ((F seedLabel).1 = (F (fibreLabel 0)).1 ∧
    (F seedLabel).2.1 = (F (fibreLabel 0)).2.1) ∨
  ∃ i, F seedLabel = F (pin i)

theorem motion_id : Motion id :=
  ⟨continuous_id,fun _ _ h => h,fun _ _ _ => rfl,fun _ _ _ h => h⟩

theorem Motion.comp (f : Motion F) (g : Motion G) : Motion (F ∘ G) :=
  ⟨f.cont.comp g.cont,fun _ _ e => f.same _ _ (g.same _ _ e),
    fun _ _ e => (f.colour _ _ (g.same _ _ e)).trans (g.colour _ _ e),
    fun _ _ k v => f.last _ _ k (g.last _ _ k v)⟩

theorem Motion.extends (f : Motion F) (g : sends G) : sends (F ∘ G) := by
  rcases g with ⟨a,b⟩ | ⟨i,w⟩
  · exact Or.inl ⟨f.same _ _ a,sub_eq_zero.mp
      ((f.colour _ _ a).trans (sub_eq_zero.mpr b))⟩
  · exact Or.inr ⟨i,congrArg F w⟩

def slide (a : Bool) (b c : Hue) (y : RowLabel) : RowLabel :=
  (a,y.2.1 + b,y.2.2 + c)

theorem slide_ok (a : Bool) (b c : Hue) : Motion (slide a b c) := by
  refine ⟨continuous_const.prod_mk
    (((continuous_fst.comp continuous_snd).add continuous_const).prod_mk
      ((continuous_snd.comp continuous_snd).add continuous_const)),fun _ _ _ => rfl,
      fun y z _ => ?_,fun y z k d => ?_⟩
  · simp [slide]
  · exact ⟨fun e => d.1 (add_right_cancel (b:=c k) e),
      fun j v => congrArg (· + c j) (d.2 j v)⟩

def strikeBits (i : ℕ) (g : Hue) : Hue :=
  fun j => g j - if j = 0 ∨ i < j then g (max (i+1) (j+1)) else 0

theorem strike_cont (i : ℕ) : Continuous (strikeBits i) := by
  apply continuous_pi
  intro j
  simp only [strikeBits]
  split
  · exact (continuous_apply _).sub (continuous_apply _)
  · exact (continuous_apply _).sub continuous_const

theorem strike_last (i : ℕ) (d : lastDiff k g h) :
    lastDiff k (strikeBits i g) (strikeBits i h) := by
  have a : ∀ j, k ≤ j → g (max (i+1) (j+1)) = h (max (i+1) (j+1)) :=
    fun j b => d.2 _ (by omega)
  constructor
  · simp only [strikeBits,a k le_rfl]
    exact fun e => d.1 (sub_left_inj.mp e)
  · intro j v
    simp [strikeBits,d.2 j v,a j v.le]

theorem strike_annuls (i : ℕ) : strikeBits i (tailBits i) = strikeBits i 0 := by
  funext j
  have b : i < max (i+1) (j+1) := by omega
  by_cases u : j = 0 ∨ i < j <;> simp [strikeBits,tailBits,b,u]

def strike (i : ℕ) (y : RowLabel) : RowLabel :=
  (true,y.2.1 + if y.1 then 0 else dot i,strikeBits i y.2.2)

theorem strike_ok (i : ℕ) : Motion (strike i) := by
  have a : Continuous (fun y : Bool => if y then (0 : Hue) else dot i) :=
    continuous_of_discreteTopology
  refine ⟨continuous_const.prod_mk
    (((continuous_fst.comp continuous_snd).add (a.comp continuous_fst)).prod_mk
      ((strike_cont i).comp (continuous_snd.comp continuous_snd))),fun _ _ _ => rfl,
    fun y z e => ?_,fun _ _ _ d => strike_last i d⟩
  simp [strike,e]

theorem strike_pin (i : ℕ) : strike i seedLabel = strike i (pin i) := by
  simp [strike,seedLabel,pin,strike_annuls]
end
end Lens

#print axioms Lens.motion_id
#print axioms Lens.Motion.comp
#print axioms Lens.Motion.extends
#print axioms Lens.slide_ok
#print axioms Lens.strike_cont
#print axioms Lens.strike_last
#print axioms Lens.strike_annuls
#print axioms Lens.strike_ok
#print axioms Lens.strike_pin
