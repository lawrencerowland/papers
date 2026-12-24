import Paired.SardAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Positivity

/-! Quantitative critical values. On a polynomial contour inside a box,
a set cut out by one band has a leftmost point. It must be a vertical
tangency or lie on the edge of the band. This avoids any assumption
about parametrisations of singular real algebraic curves. -/
noncomputable section
open Filter Topology Set Metric
namespace Paired.Sard

def frame := Icc ((-2:ℝ),(-2:ℝ)) (2,2)
def inner := Ioo (-2:ℝ) 2 ×ˢ Ioo (-2:ℝ) 2
def contour (G : Plane → ℝ) := frame ∩ {p | G p = 0}

theorem frame_compact : IsCompact frame := isCompact_Icc
theorem frame_convex : Convex ℝ frame := by
  rw [frame,← Icc_prod_Icc]
  exact (convex_Icc _ _).prod (convex_Icc _ _)
theorem inner_open : IsOpen inner := isOpen_Ioo.prod isOpen_Ioo
theorem inner_sub : inner ⊆ frame := fun _ h =>
  ⟨⟨h.1.1.le,h.2.1.le⟩,h.1.2.le,h.2.2.le⟩

variable {G f : Plane → ℝ} {p : Plane} {n : ℕ}

theorem go_left (hG : Continuous G) (hp : G p = 0) {b : ℝ} (hb : b ≠ 0)
    (hd : HasDerivAt (fun y => G (p.1,y)) b p.2) {U : Set Plane} (hu : U ∈ 𝓝 p) :
    ∃ q ∈ U, G q = 0 ∧ q.1 < p.1 := by
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp hu
  have hm : ¬ ∀ᶠ y in 𝓝 p.2, G (p.1,p.2) ≤ G (p.1,y) := fun h =>
    hb (IsLocalMin.hasDerivAt_eq_zero (f := fun y => G (p.1,y)) (a := p.2) h hd)
  have hM : ¬ ∀ᶠ y in 𝓝 p.2, G (p.1,y) ≤ G (p.1,p.2) := fun h =>
    hb (IsLocalMax.hasDerivAt_eq_zero (f := fun y => G (p.1,y)) (a := p.2) h hd)
  obtain ⟨y,hy,hy'⟩ := ((not_eventually.mp hm).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds p.2 hδ))).exists
  obtain ⟨z,hz,hz'⟩ := ((not_eventually.mp hM).and_eventually
    (eventually_mem_set.mpr (ball_mem_nhds p.2 hδ))).exists
  have hc (v : ℝ) : Continuous (fun x => G (x,v)) := hG.comp (continuous_id.prodMk continuous_const)
  have hl : G (p.1,y) < 0 := lt_of_not_ge (by simpa only [Prod.mk.eta,hp] using hy)
  have hr : 0 < G (p.1,z) := lt_of_not_ge (by simpa only [Prod.mk.eta,hp] using hz)
  have ha : ∀ᶠ x in 𝓝[<] p.1, G (x,y) < 0 ∧ 0 < G (x,z) ∧ x ∈ ball p.1 δ :=
    ((hc y).continuousAt.tendsto.eventually (gt_mem_nhds hl) |>.and
      (((hc z).continuousAt.tendsto.eventually (lt_mem_nhds hr)).and
        (eventually_mem_set.mpr (ball_mem_nhds p.1 hδ)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,⟨hx,hx',hxd⟩,hxl⟩ := (ha.and self_mem_nhdsWithin).exists
  have hv : Continuous (fun u => G (x,u)) := hG.comp (continuous_const.prodMk continuous_id)
  have h0 : (0 : ℝ) ∈ uIcc (G (x,y)) (G (x,z)) :=
    ⟨(min_le_left _ _).trans hx.le,hx'.le.trans (le_max_right _ _)⟩
  obtain ⟨w,hw,he⟩ := intermediate_value_uIcc (a := y) (b := z) hv.continuousOn h0
  have ho : (ball p.2 δ).OrdConnected := by rw [Real.ball_eq_Ioo]; infer_instance
  refine ⟨(x,w),hU ?_,he,hxl⟩
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨hxd,ho.uIcc_subset hy' hz' hw⟩

structure Curve (G : Plane → ℝ) (B : ℕ) : Prop where
  cont : Continuous G
  edge : ∀ p ∈ frame, p ∉ inner → 0 < G p
  vertical : ∀ c : ℝ, ∃ T : Finset Plane, T.card ≤ B ∧
    ∀ p, G p = 0 → p.1 = c → p ∈ T
  horizontal : ∀ c : ℝ, ∃ T : Finset Plane, T.card ≤ B ∧
    ∀ p, G p = 0 → p.2 = c → p ∈ T
  critical : ∃ T : Finset Plane, T.card ≤ B ∧
    ∀ p, G p = 0 → p ∉ T → ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun y => G (p.1,y)) b p.2

theorem Curve.compact (h : Curve G n) : IsCompact (contour G) :=
  frame_compact.inter_right (isClosed_eq h.cont continuous_const)

theorem Curve.escape (h : Curve G n) :
    ∃ E : Finset Plane, E.card ≤ n ∧ ∀ S : Set Plane, IsCompact S →
    S ⊆ contour G → S.Nonempty →
    ∃ p ∈ S, p ∈ E ∨ ¬ ∀ᶠ q in 𝓝 p, q ∈ contour G → q ∈ S := by
  obtain ⟨E,hE,he⟩ := h.critical
  refine ⟨E,hE,?_⟩
  intro S hs hh hn
  obtain ⟨p,hp,hm⟩ := hs.exists_isMinOn hn continuous_fst.continuousOn
  refine ⟨p,hp,or_iff_not_imp_left.mpr ?_⟩
  intro he' hu
  obtain ⟨hf,hg⟩ := hh hp
  have hi : p ∈ inner := by_contra fun hx => (h.edge p hf hx).ne' hg
  obtain ⟨b,hb,hd⟩ := he p hg he'
  have hU := (hu.and (eventually_mem_set.mpr (inner_open.mem_nhds hi)))
  obtain ⟨q,⟨hq,hi'⟩,heq,hlt⟩ := go_left h.cont hg hb hd hU
  exact hlt.not_ge (hm (hq ⟨inner_sub hi',heq⟩))

def mesh (N : ℕ) := (Finset.range (N+1)).image (fun i : ℕ => -2 + 4 * (i:ℝ) / N)

theorem mesh_count (N : ℕ) : (mesh N).card ≤ N+1 :=
  Finset.card_image_le.trans (by rw [Finset.card_range])

theorem mesh_cell {x : ℝ} (hx : x ∈ Icc (-2:ℝ) 2) {N : ℕ} (hN : 0 < N) :
    ∃ a ∈ mesh N, ∃ b ∈ mesh N, x ∈ Icc a b ∧ b-a ≤ 4/(N:ℝ) := by
  have hp : 0 < (N : ℝ) := by positivity
  have hh : ∃ i : ℕ, x ≤ -2+4*(↑(i+1) : ℝ)/N := by
    refine ⟨N-1,?_⟩
    rw [Nat.sub_add_cancel hN,mul_div_cancel_right₀ _ hp.ne']
    linarith [hx.2]
  let i := Nat.find hh
  have hhi : i ≤ N-1 := Nat.find_min' hh (m := N-1) (by
    rw [Nat.sub_add_cancel hN,mul_div_cancel_right₀ _ hp.ne']
    linarith [hx.2])
  have hi (k : ℕ) (hk : k ≤ N) : -2+4*(k:ℝ)/N ∈ mesh N :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : k < N+1))
  refine ⟨_,hi i (by omega),_,hi (i+1) (by omega),⟨?_,Nat.find_spec hh⟩,?_⟩
  · by_cases h0 : i = 0
    · simpa [h0] using hx.1
    have hl := Nat.find_min hh (show i-1 < Nat.find hh from Nat.sub_lt (Nat.pos_of_ne_zero h0)
      (by decide : 0 < 1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hl
    exact (lt_of_not_ge hl).le
  push_cast
  exact le_of_eq (by ring)

theorem grid_hits (L : Plane → ℝ) (N : ℕ)
    (h : ∀ c : ℝ, ∃ T : Finset Plane, T.card ≤ n ∧
        ∀ p, G p = 0 → L p = c → p ∈ T) :
    ∃ V : Finset Plane, V.card ≤ (N+1)*n ∧
      ∀ p, G p = 0 → L p ∈ mesh N → p ∈ V := by
  choose T ht hh using h
  refine ⟨(mesh N).biUnion T,?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _
      (fun i _ => ht i)).trans (by simpa using Nat.mul_le_mul_right n (mesh_count N)))
  intro p hp hl
  exact Finset.mem_biUnion.mpr ⟨_,hl,hh _ _ hp rfl⟩

theorem Curve.net (h : Curve G n) {N : ℕ} (hN : 0 < N) :
    ∃ T : Finset Plane, T.card ≤ 5*N*n ∧
      ∀ p ∈ contour G, ∃ q ∈ T, q ∈ contour G ∧ dist p q ≤ 4 / (N:ℝ) := by
  obtain ⟨E,hE,he⟩ := h.escape
  obtain ⟨X,hX,hx⟩ := grid_hits Prod.fst N h.vertical
  obtain ⟨Y,hY,hy⟩ := grid_hits Prod.snd N h.horizontal
  refine ⟨E ∪ (X ∪ Y),?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    apply (add_le_add hE ((Finset.card_union_le _ _).trans (add_le_add hX hY))).trans
    nlinarith [Nat.mul_le_mul_right n hN]
  intro p hp
  obtain ⟨a,ha,b,hb,hab,hw⟩ := mesh_cell (x := p.1) ⟨hp.1.1.1,hp.1.2.1⟩ hN
  obtain ⟨c,hc,d,hd,hcd,ht⟩ := mesh_cell (x := p.2) ⟨hp.1.1.2,hp.1.2.2⟩ hN
  let K := Icc a b ×ˢ Icc c d
  obtain ⟨q,⟨hq,h1,h2⟩,heq⟩ := he (contour G ∩ K)
    (h.compact.inter_right (isClosed_Icc.prod isClosed_Icc))
    inter_subset_left ⟨p,hp,hab,hcd⟩
  refine ⟨q,?_,hq,?_⟩
  · simp only [Finset.mem_union]
    rcases heq with e|e
    · exact Or.inl e
    right
    rcases h1.1.eq_or_lt with u|u
    · exact Or.inl (hx _ hq.2 (u ▸ ha))
    rcases h1.2.eq_or_lt with v|v
    · exact Or.inl (hx _ hq.2 (v.symm ▸ hb))
    rcases h2.1.eq_or_lt with w|w
    · exact Or.inr (hy _ hq.2 (w ▸ hc))
    rcases h2.2.eq_or_lt with j|j
    · exact Or.inr (hy _ hq.2 (j.symm ▸ hd))
    exfalso
    apply e
    have hm : Ioo a b ×ˢ Ioo c d ∈ 𝓝 q :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨u,v⟩,w,j⟩
    filter_upwards [hm] with z hz hg
    exact ⟨hg,Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le]
  exact ⟨⟨by linarith [hab.1,h1.2],by linarith [hab.2,h1.1]⟩,
    ⟨by linarith [hcd.1,h2.2],by linarith [hcd.2,h2.1]⟩⟩

theorem Curve.bands (h : Curve G n) (hf : ContinuousOn f frame) :
    ∃ E : Finset Plane, E.card ≤ n ∧ ∀ p ∈ contour G,
      ∀ s : ℝ, 0 ≤ s → (∀ e ∈ E, s < dist (f e) (f p)) →
      ∃ q ∈ contour G, dist (f q) (f p) = s := by
  obtain ⟨E,hE,he⟩ := h.escape
  refine ⟨E,hE,?_⟩
  intro p hp s hs hs'
  let K := contour G ∩ {q | dist (f q) (f p) ≤ s}
  have hc : IsCompact K := h.compact.of_isClosed_subset
    (h.compact.isClosed.isClosed_le (fun x hx => (hf.mono inter_subset_left x hx).tendsto.dist tendsto_const_nhds)
      continuousOn_const) inter_subset_left
  obtain ⟨q,⟨hq,hq'⟩,heq⟩ := he K hc inter_subset_left ⟨p,hp,by simpa using hs⟩
  refine ⟨q,hq,le_antisymm hq' ?_⟩
  by_contra! hl
  rcases heq with hh|hh
  · exact (hs' q hh).not_ge hq'
  apply hh
  have hi : q ∈ inner := by_contra fun ht => (h.edge _ hq.1 ht).ne' hq.2
  have hh' := (hf.continuousAt (mem_of_superset (inner_open.mem_nhds hi) inner_sub))
  filter_upwards [((hh'.dist (tendsto_const_nhds (x := f p))).eventually
    (gt_mem_nhds hl))] with t ht hc'
  exact ⟨hc',ht.le⟩

end Paired.Sard
