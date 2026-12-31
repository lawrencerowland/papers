import Selecting
/-! Finite approximations of a label. Only the first k input bits in each index and k digits of the anchor colour matter at level k. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}

abbrev Short (k : ℕ) := Bool × (Fin k → Fin k → Fin k → Bool) × (Fin k → Bool) × Chips k

def front (k : ℕ) (u : Tag) : Short k :=
  (u.1,(fun i j t => u.2.1 i.val j.val t.val),(fun i => u.2.2.1 i.val),take k u.2.2.2)

def fill (w : Short k) : Tag :=
  (w.1,(fun i j t => if h : i < k then if b : j < k then if c : t < k then
    w.2.1 ⟨i,h⟩ ⟨j,b⟩ ⟨t,c⟩ else false else false else false),
    (fun i => if r : i < k then w.2.2.1 ⟨i,r⟩ else false),pad w.2.2.2)

theorem base (w : Short k) : front k (fill w) = w := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i j a
    simp [front,fill]
  · apply Prod.ext
    · funext i
      simp [front,fill]
    · exact take_pad _

theorem front_cont (k : ℕ) : Continuous (front k) := by
  have e : Continuous (fun u : Tag => u.2.1) := continuous_snd.fst
  have d : Continuous (fun u : Tag => u.2.2.1) := continuous_snd.snd.fst
  exact continuous_fst.prod_mk ((continuous_pi fun i => continuous_pi fun j => continuous_pi
    fun l => (continuous_apply _).comp ((continuous_apply _).comp ((continuous_apply _).comp e))).prod_mk
    ((continuous_pi fun i => (continuous_apply _).comp d).prod_mk ((take_cont _).comp continuous_snd.snd.snd)))

theorem initial_part (e : front k u = front k v) :
    u.1 = v.1 ∧ (∀ i < k, ∀ a < k, ∀ b < k, u.2.1 i a b = v.2.1 i a b) ∧
      (∀ i < k, u.2.2.1 i = v.2.2.1 i) ∧ take k u.2.2.2 = take k v.2.2.2 := by
  have p := congrArg Prod.snd e
  have q := congrArg Prod.snd p
  have a := congrArg Prod.fst e
  have d := congrArg Prod.snd q
  exact ⟨a,fun i c j b t r =>
    congrFun (congrFun (congrFun (congrArg Prod.fst p) ⟨i,c⟩) ⟨j,b⟩) ⟨t,r⟩,
    fun i c => congrFun (congrArg Prod.fst q) ⟨i,c⟩,d⟩

theorem smaller (e : front k u = front k v) (d : m ≤ k) : front m u = front m v := by
  obtain ⟨a,b,c,f⟩ := initial_part e
  exact Prod.ext a (Prod.ext (funext fun i => funext fun j => funext fun l =>
    b _ (i.isLt.trans_le d) _ (j.isLt.trans_le d) _ (l.isLt.trans_le d))
    (Prod.ext (funext fun i => c _ (i.isLt.trans_le d)) (lower d f)))

theorem same_pick (e : front k u = front k v) (a : i < k) :
    pick u.2.2.1 i ↔ pick v.2.2.1 i := by
  have p := (initial_part e).2.2.1
  rw [pick,p _ a,pick]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun h =>
    by rw [p _ (lt_trans h a)]

theorem same_test (e : front k u = front k v) (a : i ≤ k) :
    consistent u.2.1 u.2.2.1 i → consistent v.2.1 v.2.2.1 i := by
  obtain ⟨_,b,c,_⟩ := initial_part e
  intro h j r p l m n w g t x y
  rw [← b _ (r.trans_le a) _ (m.trans_le a) _ (w.trans_le a)]
  exact h _ r ((same_pick e (r.trans_le a)).mpr p) _ m _ w g t
    ((c _ (m.trans_le a)).trans x) ((c _ (w.trans_le a)).trans y)

theorem same_enough (e : front k u = front k v) (a : i ≤ k) :
    enough u.2.2.1 r i → enough v.2.2.1 r i := by
  rintro ⟨j,p,q,w⟩
  exact ⟨j,p,q,((initial_part e).2.2.1 j (p.trans_le a)).symm.trans w⟩

end
end Lens

#print axioms Lens.base
#print axioms Lens.front_cont
#print axioms Lens.initial_part
#print axioms Lens.smaller
#print axioms Lens.same_pick
#print axioms Lens.same_test
#print axioms Lens.same_enough
