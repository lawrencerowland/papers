import Certificate.Thin
import Certificate.Jump

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open MeasureTheory
open scoped ENNReal
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}

variable {β : ℝ}

/-- All the budgets at which some allowed survey and some choice of price
ties could defeat the specified planner. -/
def uncertain (N : Ruler) (f : Plane → ℝ) (α M R : ℝ) (k t : ℕ) :=
  {b | fitsR N f M b ∧ ∃ β ∈ Ioc (0:ℝ) α, ∃ h, Admissible h ∧ Drift N f h (2*β) ∧
    ∃ shop, PricesUpTo (routes N h) (1/β) shop ∧ ¬passes shop b β M R k t}

theorem only_inside (N : Ruler) (hf : Admissible f) (size : k < 2^t) :
    uncertain N f α M R k t ⊆ cover N f α M R k := by
  rintro b ⟨hm,β,hβ,h,hh,hd,shop,hs,no⟩
  exact true_cover hf hm hβ.1 hβ.2 hh hd hs size no

theorem estimate (N : Ruler) (hf : Admissible f) (ha : 0 < α)
    (hM : 0 < M) (hr : 0 < R) (size : k < 2^t) :
    volume (uncertain N f α M R k t) ≠ ∞ ∧
      volume.real (uncertain N f α M R k t) ≤ 2*α*M+4*α*total M R k := by
  obtain ⟨hn,hw⟩ := width_cover N f ha hM hr k
  have hs := only_inside (α:=α) (M:=M) (R:=R) N hf size
  exact ⟨ne_top_of_le_ne_top hn (measure_mono hs),(measureReal_mono hs hn).trans hw⟩

theorem approved (hh : Admissible h) (ha : 0 < β)
    (hs : PricesUpTo (routes N h) (1/β) shop)
    (size : k < 2^t) (hr : 0 < R) (wide : M ≤ 2*N.diag*R^(k+1))
    (ok : passes shop b β M R k t) :
    let d := (reply shop b β M R k t).1
    ∃ T : Journey N P Q d, climbsAtMost h T (reply shop b β M R k t).2 ∧
      ∀ g, Admissible g → Drift N h g (2*β) → climbsAtMost g T b ∧
        ∀ e, ∀ U : Journey N P Q e, climbsAtMost g U b → d ≤ R*e := by
  obtain ⟨z,hz⟩ := adjusted_exists N hh b ha.le (by positivity : 0 < 1/β)
  exact real_walk hh (checked ha hs (adjusted_floor ha.le (by positivity) hz) size hr
    (fun _ hx => direct_distance hx) wide ok).robust

/-- The price comparisons use only the survey. The analysis may refer to another
fixed true hill f. The route is a single physical walk on every compatible g. -/
theorem recommend (hf : Admissible f) (hm : fitsR N f M b)
    (hβ : β ∈ Ioc (0:ℝ) α) (hh : Admissible h) (hd : Drift N f h (2*β))
    (hs : PricesUpTo (routes N h) (1/β) shop)
    (size : k < 2^t) (hr : 0 < R) (wide : M ≤ 2*N.diag*R^(k+1))
    (off : b ∉ cover N f α M R k) :
    passes shop b β M R k t ∧
    let d := (reply shop b β M R k t).1
    ∃ T : Journey N P Q d, climbsAtMost h T (reply shop b β M R k t).2 ∧
      ∀ g, Admissible g → Drift N h g (2*β) → climbsAtMost g T b ∧
        ∀ e, ∀ U : Journey N P Q e, climbsAtMost g U b → d ≤ R*e := by
  have hp : passes shop b β M R k t :=
    of_not_not (fun no => off (true_cover hf hm hβ.1 hβ.2 hh hd hs size no))
  exact ⟨hp,approved hh hβ.1 hs size hr wide hp⟩

theorem obstruction (hf : Admissible f) (hm : fitsR N f M b)
    (ha : 0 < α) (size : k < 2^t) (hr : 0 < R) (wide : M ≤ 2*N.diag*R^(k+1))
    (h : ¬ CommonWalk N f b R (2*α)) : b ∈ uncertain N f α M R k t := by
  obtain ⟨shop,hs⟩ := shop_exists N hf (1/α)
  refine ⟨hm,α,⟨ha,le_rfl⟩,f,hf,drift_self N _ (by positivity),shop,hs,?_⟩
  intro hp
  obtain ⟨T,_,hh⟩ := approved hf ha hs size hr wide hp
  exact h ⟨_,T,hh⟩

/-- The order α of the upper bound is best possible even on fixed hills.
The lower constant depends on the hill. No optimal constant on hills is asserted. -/
theorem same_order (hr : 1 < R) :
    ∃ f, Admissible f ∧ bestPass f = 400 ∧ (∀ N, ∃ d, fitsR N f d 400) ∧
    ∃ κ > 0, ∀ α ∈ Ioc (0:ℝ) 1, ∀ N : Ruler, ∀ k t : ℕ,
      k < 2^t → 4 ≤ 2*N.diag*R^(k+1) →
        Ico (412:ℝ) (412+κ*α) ⊆ uncertain N f α 4 R k t ∧
        κ*α ≤ volume.real (uncertain N f α 4 R k t) ∧
        volume.real (uncertain N f α 4 R k t) ≤ 2*α*4+4*α*total 4 R k := by
  obtain ⟨n,_,hf,hpass,hex,hi⟩ := Gate.interval R hr
  obtain ⟨κ,hκ,h⟩ := hi 0
  refine ⟨_,hf,hpass,fun N => (hex N).1,κ,hκ.1,?_⟩
  intro α ha N k t size wide
  have hR : 0 < R := by linarith
  have hin : Ico (412:ℝ) (412+κ*α) ⊆ uncertain N (Gate.terrain n 0) α 4 R k t := by
    intro b hb
    obtain ⟨hd,_,no,_⟩ := (h α ha).2.2.2 N |>.2.2 b hb
    have hm : fitsR N (Gate.terrain n 0) 4 b :=
      wait_until hd.1 (by linarith [N.diag_range.2]) le_rfl
    exact obstruction hf hm ha.1 size hR wide no
  obtain ⟨hn,hw⟩ := estimate N hf ha.1 (by norm_num : (0:ℝ) < 4) hR size
  refine ⟨hin,?_,hw⟩
  apply le_trans _ (measureReal_mono hin hn)
  rw [Real.volume_real_Ico_of_le (by linarith [mul_pos hκ.1 ha.1])]
  linarith

end Bands
end Route
