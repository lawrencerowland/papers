import Certificate.Stretch
import Certificate.Scarce

noncomputable section
open Set Filter Topology Real TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open scoped ContDiff
open Detours.Descent (Account)
namespace Route
namespace Stretch

variable {N : Ruler} {f h : Plane → ℝ} {b c d s ε L x y : ℝ}

theorem stays_high (h : fitsR N (change b ε ∘ f) d b)
    (hf : Admissible f) (hb : 0 ≤ b) (hb' : b < 800) (he : 0 < ε)
    (hm : StrictMonoOn (change b ε) (Icc 0 800)) :
    fitsR N f d (b/(1+ε)) := by
  obtain ⟨T,w,hw,hi⟩ := h
  have hp : 0 < 1+ε := by linarith
  have hi' (t) (ht : t ∈ Icc (0:ℝ) d) :
      change b ε (f (T.go t)) = f (T.go t)+ε*(f (T.go t)-800) := by
    have hl := (hi _ _ le_rfl ht.1 ht.2).2
    have hu := (hi _ _ ht.1 ht.2 le_rfl).1
    have hP : f P = 800 := hf.left
    simp only [Function.comp_apply,T.start,hP,top hb hb'] at hl
    apply upper hb'
    have hc := upper hb' ε (le_refl (800-b))
    apply (hm.le_iff_le (by constructor <;> linarith : 800-b ∈ Icc (0:ℝ) 800)
      (height_range hf _ (T.inside t))).mp
    rw [hc]
    linarith [mul_nonneg he.le hb]
  refine ⟨T,fun t => w t/(1+ε),?_,?_⟩
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right hw hp.le
  intro u v hu huv hv
  obtain ⟨h₁,h₂⟩ := hi _ _ hu huv hv
  refine ⟨div_le_div_of_nonneg_right h₁ hp.le,?_⟩
  rw [← sub_div,le_div_iff₀ hp]
  simp only [Function.comp_apply,hi' u ⟨hu,huv.trans hv⟩,hi' v ⟨hu.trans huv,hv⟩] at h₂
  simp only [Function.comp_apply]
  linarith

theorem strictly_lower (hf : Admissible f) (hb : 0 < b) (hb' : b < 800) (hs : 0 < s) :
    ∃ h, Admissible h ∧ (∀ N, Drift N f h s) ∧
      ∃ c < b, ∀ (N : Ruler) (d : ℝ), fitsR N h d b → fitsR N f d c := by
  obtain ⟨ε,he,hm,hh,hd⟩ := edit_exists hf hb.le hb' hs
  refine ⟨_,hh,hd,b/(1+ε),(div_lt_iff₀ (by linarith : 0 < 1+ε)).mpr ?_,
    fun _ _ h => stays_high h hf hb.le hb' he hm⟩
  linarith [mul_pos hb he]

end Stretch

variable {N : Ruler} {f : Plane → ℝ} {b d M R s : ℝ}

/-- The identical continuous walk is valid on every compatible hill.
The comparison is against every affordable competitor on that very hill. -/
def CommonWalk (N : Ruler) (f : Plane → ℝ) (b R s : ℝ) :=
  ∃ d, ∃ T : Journey N P Q d, ∀ h, Admissible h → Drift N f h s →
    climbsAtMost h T b ∧ ∀ e, ∀ U : Journey N P Q e, climbsAtMost h U b → d ≤ R*e

/-- Even the walker who knows the true hill may pick a different walk on each. -/
def NearbyLengths (N : Ruler) (f : Plane → ℝ) (b : ℝ) :=
  ∀ R > 1, ∃ s > 0, ∀ h, Admissible h → Drift N f h s →
    ∀ d, shortestR N f b d → ∃ e, fitsR N h e b ∧ e ≤ R*d

theorem common_on_map (hf : Admissible f) (h : Reliable N f b M) (hr : 1 < R) :
    ∃ s > 0, CommonWalk N f b R s := by
  obtain ⟨δ,hd,he⟩ := h R hr
  obtain ⟨z,x,ht⟩ := readings_exist N hf b M R hd
  obtain ⟨T,_,hc⟩ := dispatch hf hd (by linarith) (he _ ⟨hd,le_rfl⟩) ht
  exact ⟨_,by positivity,x.1,T,hc⟩

theorem common_lengths (hf : Admissible f) (h : ∀ R > 1, ∃ s > 0, CommonWalk N f b R s) :
    NearbyLengths N f b := by
  intro R hr
  obtain ⟨s,hs,d,T,hT⟩ := h R hr
  refine ⟨s,hs,?_⟩
  rintro g hg hd e ⟨⟨U,hu⟩,_⟩
  exact ⟨d,⟨T,T.bill.mp ((ascent hg T).mpr (hT g hg hd).1)⟩,
    (hT f hf (drift_self N f hs.le)).2 e U ((ascent hf U).mp (U.bill.mpr hu))⟩

theorem nearby_regular (hf : Admissible f) (hb : 0 < b) (hb' : b < 800)
    (h : NearbyLengths N f b) : Regular N f b := by
  intro d hd q hq
  have hp : 0 < d := by linarith [(minimum N hd.1).1]
  obtain ⟨s,hs,he⟩ := h (q/d) ((one_lt_div hp).mpr hq)
  obtain ⟨g,hg,hg',c,hc,hc'⟩ := Stretch.strictly_lower hf hb hb' hs
  obtain ⟨e,hew,he'⟩ := he g hg (hg' _) d hd
  rw [div_mul_cancel₀ _ hp.ne'] at he'
  exact ⟨c,hc,wait_until (hc' _ _ hew) he' le_rfl⟩

theorem genuine_criterion (hf : Admissible f) (hm : fitsR N f M b)
    (hb : 0 < b) (hb' : b < 800) :
    (Regular N f b ↔ StableSurveys N f b M) ∧
    (Regular N f b ↔ ∀ R > 1, ∃ s > 0, CommonWalk N f b R s) ∧
    (Regular N f b ↔ NearbyLengths N f b) := by
  have he (h : Regular N f b) : ∀ R > 1, ∃ s > 0, CommonWalk N f b R s :=
    fun _ hr => common_on_map hf (h.reliable hf hm) hr
  have hu := nearby_regular (N:=N) hf hb hb'
  exact ⟨survey_criterion hf hm,⟨he,fun h => hu (common_lengths hf h)⟩,
    ⟨fun h => common_lengths hf (he h),hu⟩⟩

end Route
