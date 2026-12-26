import Water.Profile

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Echo
open Paired Paired.Sard

open Last Thread

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! Select the first arrival at each positive row *after* the
last visit to zero. The selector need only be continuous at zero. -/

variable {X Y : ℝ → ℝ}

theorem leave (hw : Walk X Y) :
    ∃ a ∈ times, a < 1 ∧ Y a = 0 ∧ ∀ t ∈ Ioc a 1, 0 < Y t := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hw.2.1
    (show (0:ℝ) ∈ Icc (Y (-1)) (Y 1) by rw [hw.2.2.2.1,hw.2.2.2.2.2.1];norm_num)
  let K := {t ∈ times | Y t = 0}
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hw.2.1 continuousOn_const) (fun _ h => h.1)
  obtain ⟨s,⟨hs,h₀⟩,hG⟩ := hk.exists_isGreatest ⟨a,ha,he⟩
  have hy1 := hw.2.2.2.2.2.1
  have h1 : s < 1 := hs.2.lt_of_ne fun h => by subst s;linarith
  refine ⟨s,hs,h1,h₀,fun b hb => ?_⟩
  by_contra! h
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc hb.2 (hw.2.1.mono (Icc_subset_Icc
    (hs.1.trans hb.1.le) le_rfl)) (show (0:ℝ) ∈ Icc (Y b) (Y 1) from ⟨h,by linarith⟩)
  exact (hb.1.trans_le ht.1).not_ge (hG ⟨⟨hs.1.trans (hb.1.le.trans ht.1),ht.2⟩,hz⟩)

theorem select_rows (hw : Walk X Y) (ha : a ∈ times) (ha' : a < 1) (ha₀ : Y a = 0)
    (hp : ∀ t ∈ Ioc a 1, 0 < Y t) :
    ∃ T : ℝ → ℝ, MapsTo T (Ioc 0 1) (Icc a 1) ∧ MonotoneOn T (Ioc 0 1) ∧
      (∀ y ∈ Ioc 0 1, Y (T y) = y) ∧ Tendsto T (𝓝[>] 0) (𝓝 a) := by
  have hc := hw.2.1.mono (Icc_subset_Icc ha.1 le_rfl)
  have hi (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : ∃ s, IsLeast {t ∈ Icc a 1 | Y t = r} s := by
    have hs : IsClosed {t ∈ Icc a 1 | Y t = r} := isClosed_Icc.isClosed_eq hc continuousOn_const
    apply (isCompact_Icc.of_isClosed_subset hs (fun _ hv => hv.1)).exists_isLeast
    exact intermediate_value_Icc ha.2 hc (by rw [ha₀,hw.2.2.2.2.2.1];exact ⟨hr.1.le,hr.2⟩)
  choose! T hT using hi
  have he {r s : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hs : s ∈ Icc a 1) (h : r ≤ Y s) :
      T r ≤ s := by
    obtain ⟨t,ht,h'⟩ := intermediate_value_Icc hs.1 (hc.mono (Icc_subset_Icc le_rfl hs.2))
      (show r ∈ Icc (Y a) (Y s) from ⟨ha₀.trans_le hr.1.le,h⟩)
    exact ((hT r hr).2 ⟨⟨ht.1,ht.2.trans hs.2⟩,h'⟩).trans ht.2
  refine ⟨T,fun _ h => (hT _ h).1.1,fun x hx y hy h =>
    he hx (hT _ hy).1.1 (h.trans_eq (hT _ hy).1.2.symm),fun _ h => (hT _ h).1.2,?_⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ha' (lt_add_of_pos_right a hε))
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  have hp' := hp s ⟨hs,hs₁.le⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hp' zero_lt_one)] with r hr
  have h := lt_min_iff.mp hr.2
  have hv : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,h.2.le⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hT _ hv).1.1.1)]
  linarith [he hv ⟨hs.le,hs₁.le⟩ h.1.le]

theorem monotone_exit (h : feasible (bank u) 400) :
    ∃ c : ℝ, ∃ L : ℝ → ℝ, Tendsto L (𝓝[>] 0) (𝓝 c) ∧
      (∀ y ∈ Ioc (0:ℝ) 1, 400 ≤ bank u (L y,y)) ∧
      MonotoneOn (fun y => bank u (L y,y)) (Ioc 0 1) := by
  obtain ⟨X,Y,hw,hf⟩ := h
  let g := fun t => bank u (X t,Y t)
  have h₀ : g (-1) = 800 := by unfold g;rw [hw.2.2.1,hw.2.2.2.1,(Thread.valid u).left]
  obtain ⟨a,ha,ha₁,hz,hp⟩ := leave hw
  obtain ⟨T,ht,hm,he,hT⟩ := select_rows hw ha ha₁ hz hp
  have hin (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : T y ∈ times :=
    ⟨ha.1.trans (ht hy).1,(ht hy).2⟩
  have hT' : Tendsto T (𝓝[>] 0) (𝓝[times] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,(show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 from Ioc_mem_nhdsGT zero_lt_one).mono hin⟩
  have hb : g a ≤ 400 := by
    have hv : g a ≤ level (Y a) := below (setting u (Y a)) (X a) (hw.2.2.2.2.2.2 a ha).2
    rwa [hz,pass_row] at hv
  refine ⟨X a,X ∘ T,(hw.1 a ha).tendsto.comp hT',fun y hy => ?_,?_⟩
  · have hd : g (-1) - g (T y) ≤ 400 := includes_drop hf (hin _ hy)
    have hv : 400 ≤ g (T y) := by linarith
    simpa only [g,Function.comp_apply,he _ hy] using hv
  intro x hx y hy h
  have hh : g (T x) ≤ g (T y) := later_rise hf h₀ hb ha.1 (ht hx).1 (hm hx hy h) (ht hy).2
  simpa only [g,Function.comp_apply,he _ hx,he _ hy] using hh

end Water.Echo
