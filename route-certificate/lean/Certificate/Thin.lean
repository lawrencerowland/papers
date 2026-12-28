import Certificate.Extent
import Certificate.Genuine

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open MeasureTheory
open scoped ENNReal
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}

variable {β : ℝ}

def least (N : Ruler) (f : Plane → ℝ) (q : ℝ) :=
  sInf {c | fitsR N f q c}

def startBand (N : Ruler) (f : Plane → ℝ) (α M : ℝ) :=
  Icc (least N f M) (least N f M+2*α*M)

def middle (N : Ruler) (f : Plane → ℝ) (α q : ℝ) :=
  Icc (least N f q-2*α*q) (least N f q+2*α*q)

/-- Entirely determined by the fixed hill, the error ceiling, and the
distance scales. The survey in use need not be this hill. -/
def cover (N : Ruler) (f : Plane → ℝ) (α M R : ℝ) (k : ℕ) :=
  startBand N f α M ∪ sweep M R k (middle N f α)

theorem least_le (hx : fitsR N f q c) : least N f q ≤ c :=
  csInf_le (show BddBelow {c | fitsR N f q c} from ⟨0,fun _ h => (minimum N h).2⟩) hx

theorem least_attained (hf : Admissible f) (hx : fitsR N f q c) :
    fitsR N f q (least N f q) := by
  apply close_budget hf.smooth.continuous
  intro b h
  obtain ⟨a,ha,hu⟩ := exists_lt_of_csInf_lt
    (show {c | fitsR N f q c}.Nonempty from ⟨_,hx⟩) h
  exact wait_until ha le_rfl hu.le

theorem no_safe (hc : Calibrated N f h (2*β)) (he : β ≤ α)
    (hn : ¬ready (routes N h) b β q) (hw : ∃ c, fitsR N f q c) :
    b ≤ least N f q + 2*α*q := by
  rw [← sub_le_iff_le_add]
  apply le_csInf hw
  intro c hu
  have hf : fitsR N f q c := hu
  have hq : 0 ≤ q := by linarith [(minimum N hf).1]
  by_contra! hh
  exact hn ⟨(q,c+2*β*q/2),fit_error hc hf,le_rfl,by
    simp only [Safe]
    linarith [mul_le_mul_of_nonneg_right he hq]⟩

theorem warning_middle (hc : Calibrated N f h (2*β)) (he : β ≤ α)
    (hw : warning (routes N h) b β q) : b ∈ middle N f α q := by
  obtain ⟨hn,x,hx,hq,hu⟩ := hw
  have hf : fitsR N f q (x.2+2*β*x.1/2) :=
    wait_until (fit_error hc.symm hx) hq.le le_rfl
  have hp : 0 ≤ q := by linarith [(minimum N hf).1]
  exact ⟨by linarith [least_le hf,mul_le_mul_of_nonneg_right he hp],
    no_safe hc he hn ⟨_,hf⟩⟩

theorem true_cover (hf : Admissible f) (hm : fitsR N f M b)
    (ha : 0 < β) (he : β ≤ α) (hh : Admissible h) (hd : Drift N f h (2*β))
    (hs : PricesUpTo (routes N h) (1/β) shop)
    (size : k < 2^t) (no : ¬passes shop b β M R k t) :
    b ∈ cover N f α M R k := by
  have hc := calibrated hf hh hd
  by_cases home : ready (routes N h) b β M
  · obtain ⟨z,hz⟩ := adjusted_exists N hh b ha.le (by positivity : 0 < 1/β)
    obtain ⟨i,hi,hw⟩ := locate ha hs (adjusted_floor ha.le (by positivity) hz) size home no
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨Finset.mem_range.mpr hi,warning_middle hc he hw⟩⟩)
  exact Or.inl ⟨least_le hm,no_safe hc he home ⟨_,hm⟩⟩

theorem width_cover (N : Ruler) (f : Plane → ℝ) (ha : 0 < α) (hM : 0 < M)
    (hr : 0 < R) (k : ℕ) :
    volume (cover N f α M R k) ≠ ∞ ∧
    volume.real (cover N f α M R k) ≤ 2*α*M + 4*α*total M R k := by
  have hn : volume (startBand N f α M) ≠ ∞ := by
    rw [startBand,Real.volume_Icc];exact ENNReal.ofReal_ne_top
  have h' : volume (sweep M R k (middle N f α)) ≠ ∞ :=
    sweep_finite _ (fun _ _ => by rw [middle,Real.volume_Icc];exact ENNReal.ofReal_ne_top)
  refine ⟨(measure_union_lt_top hn.lt_top h'.lt_top).ne,(measureReal_union_le _ _).trans
    (add_le_add ?_ (sweep_bound hM hr ?_))⟩
  · rw [startBand,Real.volume_real_Icc_of_le (by linarith [mul_pos ha hM])]
    linarith
  intro q hq
  rw [middle,Real.volume_real_Icc_of_le (by linarith [mul_pos ha hq])]
  linarith

end Bands
end Route
