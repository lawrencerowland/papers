import Detours.East

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {f : Plane → ℝ} {s d u : ℝ}

def responsive (f : Plane → ℝ) :=
  ∀ s ∈ Ioo (0:ℝ) 400, ∀ d, crosses f s d → ∀ u > (0:ℝ), ∃ t > s, crosses f t (d+u)

theorem from_raw (b : ℝ) : responsive (Last.raw b) := by
  intro s hs D hD a ha
  have he : critical (Last.raw b) s = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro p ⟨hp,hp',hg⟩
    exact (regular hp (by rwa [hp'] : Last.raw b p ∈ Ioo (0:ℝ) 400)) hg
  have h : Nonempty (Trip (allow (Last.raw b) s (critical (Last.raw b) s)) P Q D) := by
    rw [allow,he,diff_empty];exact hD
  exact improve (Last.valid b) hs.1 h.some ha

theorem Relabel.respond {h : ℝ → ℝ} (H : Relabel h) (hf : responsive f) :
    responsive (h ∘ f) := by
  intro t ht D hD a ha
  obtain ⟨z,_,rfl⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 400 by norm_num)
    H.smooth.continuous.continuousOn
    (show t ∈ Icc (h 0) (h 400) by rw [H.bottom,H.pass];exact Ioo_subset_Icc_self ht)
  have hz : z ∈ Ioo (0:ℝ) 400 :=
    ⟨H.order.lt_iff_lt.mp (H.bottom.trans_lt ht.1),
      H.order.lt_iff_lt.mp (ht.2.trans_eq H.pass.symm)⟩
  obtain ⟨w,hw,hw'⟩ := hf z hz D ((H.distance f z D).mp hD) a ha
  exact ⟨_,H.order hw,(H.distance ..).mpr hw'⟩

theorem diagonal (hf : Admissible f) : ∃ t > 0, crosses f t 4 := by
  let γ := fun z : ℝ => (z,z)
  have hi (z : ℝ) (hz : z ∈ Icc (-1:ℝ) 1) : γ z ∈ Sard.inner :=
    ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
  have H : Continuous γ := by unfold γ;fun_prop
  have hs : (-1:ℝ) ≤ 1 := by norm_num
  obtain ⟨b,hb,hb'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs)
    (hf.smooth.continuous.comp H).continuousOn
  refine ⟨_,hf.pos _ (hi b hb),?_⟩
  change Nonempty (Trip (Water.Detour.dry f (f (γ b))) (γ (-1)) (γ 1) 4)
  rw [show (4:ℝ) = 2*1-2*(-1) by norm_num]
  apply clock (γ:=γ) (v:=fun t => 2*t) (K:=Water.Detour.dry f (f (γ b))) hs
    (fun z hz => ⟨inner_sub (hi z hz),hb' hz⟩) (by fun_prop)
  intro x _ y _ hxy
  simp only [span,γ,abs_of_nonpos (sub_nonpos.mpr hxy)]
  linarith

theorem moves (hf : Admissible f) (hr : responsive f) (hs : s < 400)
    (hd : crosses f s d) (hu : 0 < u) : ∃ t > s, crosses f t (d+u) := by
  rcases lt_or_ge 0 s with h|h
  · exact hr s ⟨h,hs⟩ d hd u hu
  obtain ⟨t,ht,h'⟩ := diagonal hf
  have hb := hd.some.cost
  norm_num [span,P,Q] at hb
  exact ⟨_,h.trans_lt ht,Water.Detour.longer h' (by linarith)⟩

theorem continuous_length (hf : Admissible f) (hs : bestPass f = 400) (hr : responsive f) :
    ContinuousOn (L f) (Ioi (0:ℝ)) := by
  intro δ hδ
  have hd : 0 < δ := hδ
  apply ContinuousAt.continuousWithinAt
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have H : Continuous (fun x : ℝ => (400-x,b)) := by fun_prop
    have hn : (400-δ,b) ∈ {x : ℝ × ℝ | crosses f x.1 x.2}ᶜ := by
      intro h
      have he := (budget_at hf hs (sub_lt_self 400 hd)).mp h
      rw [sub_sub_cancel] at he
      exact hb.not_ge he
    have ha := (book hf.smooth.continuous).isOpen_compl.mem_nhds hn
    filter_upwards [H.continuousAt.preimage_mem_nhds (x:=δ) ha,lt_mem_nhds hd] with x hx hx'
    apply lt_of_not_ge
    intro h
    exact hx ((budget_at hf hs (sub_lt_self 400 hx')).mpr (by rwa [sub_sub_cancel]))
  intro b hb
  obtain ⟨w,hw,hw'⟩ := exists_between hb
  obtain ⟨h,_⟩ := attained hf hd
  rw [hs] at h
  obtain ⟨t,ht,hh⟩ := moves hf hr (sub_lt_self _ hd) h (sub_pos.mpr hw)
  rw [add_sub_cancel] at hh
  filter_upwards [lt_mem_nhds (show 400-t < δ by linarith),lt_mem_nhds hd] with x hx hx'
  have h' := (budget_at hf hs (sub_lt_self 400 hx')).mp (Water.Detour.lower hh
    (by linarith [show 400-t<x from hx]))
  rw [sub_sub_cancel] at h'
  exact h'.trans_lt hw'

end Jump
end Detours
