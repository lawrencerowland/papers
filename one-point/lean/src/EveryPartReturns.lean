import MovingCore
/-! An inclusion-minimal plan recurs as a whole in Hausdorff distance. Every sufficiently good upper return must also hit every prescribed part. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X} {x y z : X} {K J U V : Set X}
variable {P : ℕ → Set X} {ε δ : ℝ} {n b t : ℕ}

def fullShape (T : X → X) (K : Set X) :=
  ∀ r : ℝ, 0 < r → Often (fun n => 0 < n ∧
    T^[n] '' K ⊆ thickening r K ∧ K ⊆ thickening r (T^[n] '' K))

theorem visit_each_part (c : Continuous T) (h : irredundant T x K) (l : 0 < ε) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ n : ℕ, MapsTo T^[n] K V →
      K ⊆ thickening ε (T^[n] '' K) := by
  let B := fun y : K => ball y.val (ε/2)
  have b : K ⊆ ⋃ y, B y := fun y a => mem_iUnion.mpr ⟨⟨y,a⟩,mem_ball_self (half_pos l)⟩
  obtain ⟨F,v⟩ := h.1.1.isCompact.elim_finite_subcover B (fun _ => isOpen_ball) b
  have a (y : K) : (K ∩ B y).Nonempty :=
    ⟨y.val,y.property,mem_ball_self (half_pos l)⟩
  choose W o g w using fun y => required_hit c h isOpen_ball (a y)
  refine ⟨⋂ y ∈ F, W y,isOpen_biInter_finset fun y _ => o y,
    fun _ z => mem_iInter₂.mpr fun y _ => g y z,fun n f z u => ?_⟩
  obtain ⟨y,r,s⟩ := mem_iUnion₂.mp (v u)
  obtain ⟨p,d,e⟩ := w y n (fun _ j => mem_iInter₂.mp (f j) y r)
  exact mem_thickening_iff.mpr ⟨p,d,(dist_triangle_right z p y.val).trans_lt
    ((add_lt_add (mem_ball.mp s) (mem_ball.mp e)).trans_eq (add_halves _))⟩

theorem returns_shape (c : Continuous T) (h : irredundant T x K) :
    fullShape T K := by
  intro r p
  obtain ⟨V,o,b,z⟩ := visit_each_part c h p
  apply (upper_of_carries h.1 _ (o.inter isOpen_thickening)
    (subset_inter b (self_subset_thickening p K))).weaken
  rintro n ⟨e,t⟩
  exact ⟨e,image_subset_iff.mpr (fun _ u => (t u).2),z n (fun _ u => (t u).1)⟩

theorem returns_both (c : Continuous T) (h : irredundant T x K) {ε : ℝ} (l : 0 < ε) :
    Often (fun n => 0 < n ∧ hausdorffDist (T^[n] '' K) K < ε ∧
      T^[n] x ∈ thickening ε K) := by
  have q := half_pos l
  obtain ⟨V,o,b,z⟩ := visit_each_part c h q
  apply (h.1.2.2 _ (o.inter isOpen_thickening)
    (subset_inter b (self_subset_thickening q K))).weaken
  rintro n ⟨e,t,g⟩
  refine ⟨e,lt_of_le_of_lt (hausdorffDist_le_of_mem_dist q.le ?_ ?_) (half_lt_self l),
    thickening_mono (half_lt_self l).le _ t.2⟩
  · rintro _ ⟨y,a,rfl⟩
    obtain ⟨w,r,j⟩ := mem_thickening_iff.mp (g y a).2
    exact ⟨w,r,j.le⟩
  intro y a
  obtain ⟨w,r,j⟩ := mem_thickening_iff.mp (z n (fun _ u => (g _ u).1) a)
  exact ⟨w,r,j.le⟩
end
end Lens

#print axioms Lens.visit_each_part
#print axioms Lens.returns_shape
#print axioms Lens.returns_both
