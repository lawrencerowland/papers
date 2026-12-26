import Detours

/- Keep the intended statements here, separate from their proofs. -/
noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ENNReal ContDiff Classical NNReal symmDiff
open Water Water.Detour Detours Detours.Waves Detours.Waves.Route Detours.Eye
namespace DetourClaim

def record (f g : Plane → ℝ) :=
  Measure.map f ground = Measure.map g ground ∧ Columns f g ∧
  Spiral.SameImages Wrap.box 800 1 (Wrap.profile3D f) (Wrap.profile3D g)

def blocked (f : Plane → ℝ) :=
  Admissible f ∧ Last.link f 400 ∧ bestPass f = 400 ∧
  (∀ a, a ∈ floors f ↔ a < 400) ∧ (∀ d, Last.feasible f d ↔ 400 < d)

def exceeds (f : Plane → ℝ) (R : ℝ → ℝ) :=
  ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L f δ

def overtakes (f g : Plane → ℝ) :=
  ∀ C : ℝ, ∀ a > (0:ℝ), ∃ δ ∈ Ioo 0 a, C * L g δ < L f δ

def markAt (n : ℕ) := 400 * smoothTransition ((1/(4*((n:ℝ)+0)))/2)

def closeAt (f g : Plane → ℝ) (δ D : ℝ) :=
  L f δ ≤ D * L g δ ∧ L g δ ≤ D * L f δ

def replica (f g : Plane → ℝ) (r : ℝ → ℝ) (η : ℝ) :=
  Admissible g ∧ bestPass g = 400 ∧ record g f ∧
  ContinuousOn (L g) (Ioi 0) ∧ Last.link g 400 ∧
  (∀ p, g p ≠ f p → p.1 ∈ Ioo 0 η ∧ |g p-400| < η/2 ∧ |f p-400| < η/2) ∧
  (∀ p, |g p - f p| < η) ∧
  (∀ a, η ≤ |a-400| → Water.Detour.dry g a = Water.Detour.dry f a) ∧
  (∀ δ ≥ η, L g δ = L f δ) ∧
  (∀ᶠ δ in 𝓝[>] (0:ℝ), r δ / 8 ≤ L g δ ∧ L g δ ≤ 74*r δ ∧ (200 ≤ r δ → L g δ ≤ 8*r δ)) ∧
  (Tendsto r (𝓝[>] 0) atTop → 400 ∉ floors g) ∧
  (¬ Tendsto r (𝓝[>] 0) atTop → ∃ d, crosses g 400 d)

def matching (M : Set (ℝ × ℝ≥0)) (T : Set ℝ) (X : Finset ℝ)
    (m : ℕ) (ε d : ℝ) (g : Plane → ℝ) :=
  Admissible g ∧ bestPass g = 400 ∧ record g (Last.hill 0) ∧
  (∀ b ∈ M, volume (Water.Detour.dry g b.1 ∆ Water.Detour.dry (Last.hill 0) b.1)
    ≤ ENNReal.ofReal (b.2:ℝ)) ∧
  (∀ t ∈ T, crosses g t d ↔ crosses (Last.hill 0) t d) ∧
  (∀ x ∈ X, ∀ y : ℝ, g (x,y) = Last.hill 0 (x,y) ∧
    ∀ j : ℕ, iteratedFDeriv ℝ j g (x,y) = iteratedFDeriv ℝ j (Last.hill 0) (x,y)) ∧
  (∀ j ≤ m, ∀ p ∈ frame, ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j (Last.hill 0) p‖ < ε) ∧
  (∀ p, |g p - Last.hill 0 p| < ε)

open Detours.Fieldwork

def returns {Ω S : Type} (M : Machine S) (init : Ω → S) (f : Plane → ℝ) (b : Bool) :=
  {seed : Ω | ∃ n : ℕ, run M f n (init seed) = some b}

def reports {Ω A : Type} (M : Bank.Meter A) (i : Ω → A) (f : Plane → ℝ) (b : Bool) :=
  {seed : Ω | ∃ n : ℕ, Bank.ask M f n (i seed) = some b}

def impassable (B : ℝ → ℝ) (g : Plane → ℝ) :=
  Admissible g ∧ bestPass g = 400 ∧ record g (Last.hill 0) ∧
  ContinuousOn (L g) (Ioi 0) ∧ Last.link g 400 ∧ 400 ∉ floors g ∧
  Tendsto (L g) (𝓝[>] 0) atTop ∧ Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0)

def budgeted (f : Plane → ℝ) (b d : ℝ) :=
  ∃ T : Trip frame P Q d, Within (fun t => f (T.go (d * ((t+1)/2)))) b

def cheapest (f : Plane → ℝ) (l d b : ℝ) :=
  budgeted f b d ∧ ∀ t c, budgeted f c t → d + l*b ≤ t + l*c

def everyDip (f : Plane → ℝ) (δ : ℝ) :=
  sInf {d | budgeted f (800-bestPass f+δ) d}

theorem shortest (f : Plane → ℝ) (hf : Admissible f) (δ : ℝ) (hd : 0 < δ) :
    crosses f (bestPass f - δ) (L f δ) ∧
    ∀ D, crosses f (bestPass f - δ) D → L f δ ≤ D := attained hf hd

theorem rate (f : Plane → ℝ) (hf : Admissible f) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun δ : ℝ => δ^p * L f δ) (𝓝[>] 0) (𝓝 0) := subpower hf _ hp

theorem two_sides (f : Plane → ℝ) (hf : Admissible f)
    (α A h : ℝ) (ha : 0 < α) (hA : 0 ≤ A) (hh : 0 < h)
    (ht : ∀ r ∈ Ioo 0 h, (Measure.map f ground) (Icc (bestPass f-r) (bestPass f+r))
      ≤ ENNReal.ofReal (A*r^α)) : ∃ D, crosses f (bestPass f) D :=
  thin_crossing hf ha hA hh ht

theorem below (f : Plane → ℝ) (hf : Admissible f)
    (β B h : ℝ) (hb : 1 < β) (hB : 0 ≤ B) (hh : 0 < h)
    (ht : ∀ r ∈ Ioo 0 h, (Measure.map f ground).real (Ico (bestPass f-r) (bestPass f))
      ≤ B*√r / (1+log (1/r))^β) :
    ∃ D, crosses f (bestPass f) D ∧ bestPass f ∈ floors f := Wet.logarithm hf hb hB hh ht

theorem reversals (R : ℝ → ℝ)
    (hr : ∀ p : ℝ, 0 < p → Tendsto (fun δ : ℝ => δ^p * R δ) (𝓝[>] 0) (𝓝 0))
    (ε : ℝ) (he : 0 < ε) (X : Set ℝ) (hx : X.Finite) :
    ∃ f g : Plane → ℝ, blocked f ∧ blocked g ∧
      record f (Last.hill 0) ∧ record g (Last.hill 0) ∧ record f g ∧
      (∀ x ∈ X, ∀ y, f (x,y) = g (x,y)) ∧ (∀ p, |f p-g p| < ε) ∧
      (∀ a, ε ≤ |a-400| → Detour.dry f a = Detour.dry g a) ∧
      (∀ δ ≥ ε, L f δ = L g δ) ∧
      exceeds f R ∧ exceeds g R ∧ overtakes f g ∧ overtakes g f := by
  simpa only [Last.alternatives,one_ne_zero,and_false,or_false,blocked] using
    leapfrog R hr ε he X hx

theorem all_targets (F : ℕ → ℕ) (hm : Monotone F) :
    (∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop, (F n:ℝ) ≤ exp (c*n)) ↔
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ record g (Last.hill 0) ∧
      (Tendsto F atTop atTop → blocked g) ∧
      ∀ n ≥ 33, L g (markAt n) ∈ Icc ((F n:ℝ)/8) (265+6*F n) := by
  simpa only [Last.alternatives,one_ne_zero,and_false,or_false,blocked] using
    classification F hm

theorem any_hill (f : Plane → ℝ) (hf : Admissible f) :
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ record g (Last.hill 0) ∧
      (∀ n ≥ 33, L g (markAt n) ∈ Icc (L f (markAt n) / 8) (74 * L f (markAt n))) ∧
      (∀ D, crosses f (bestPass f) D → crosses g 400 (74*D)) ∧
      (∀ D, crosses g 400 D → crosses f (bestPass f) (8*D)) := copy_length hf

theorem two_hills (i : ℕ) :
    record (exhibit i) (Last.hill 0) ∧ blocked (exhibit i) ∧
      ∀ n ≥ 33, L (exhibit i) (markAt n) ∈
        Icc ((target i n:ℝ)/8) (265+6*(target i n:ℝ)) := by
  simpa only [Last.alternatives,one_ne_zero,and_false,or_false,blocked] using
    example_checked i

theorem alternate (k i j : ℕ) (hk : 1 ≤ k) (hi : k%2 = i%2) (hj : k%2 ≠ j%2) :
    (1000000:ℝ)^(2*k-1) * L (exhibit j) (markAt (32+k^4)) ≤
      2168 * L (exhibit i) (markAt (32+k^4)) := reversal hk hi hj

theorem ranges {K : Type} [TopologicalSpace K] (T : Scene K) (E H : ℝ)
    (h : E < H) (i j : K) (hi : source T E i) (hj : source T H j) :
    0 < horizon T E - horizon T H ∧
    T.r i ≤ (H-E)/(horizon T E-horizon T H) ∧
    (H-E)/(horizon T E-horizon T H) ≤ T.r j := range_bracket h hi hj

theorem derivatives {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (T : Scene K) (E : ℝ) :
    ∃ i j, source T E i ∧ source T E j ∧
      (∀ k, source T E k → T.r i ≤ T.r k ∧ T.r k ≤ T.r j) ∧
      HasDerivWithinAt (horizon T) (-(T.r i)⁻¹) (Iio E) E ∧
      HasDerivWithinAt (horizon T) (-(T.r j)⁻¹) (Ioi E) E := eye_test T E

theorem middle {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (T : Scene K) (E h : ℝ) :
    2*horizon T E = horizon T (E-h) + horizon T (E+h) ↔
      ∃ k, source T (E-h) k ∧ source T E k ∧ source T (E+h) k := third T E h

theorem gap {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (T : Scene K) (E h : ℝ) (hh : 0 < h)
    (hc : 2*horizon T E < horizon T (E-h) + horizon T (E+h)) :
    ∀ k, T.r k = virtualRange T E h → T.z k < predicted T E h := Eye.missing hh hc

theorem harmonic {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (T : Scene K) (E h : ℝ) (hh : 0 < h) (i j : K)
    (hi : source T (E-h) i) (hi' : source T E i)
    (hj : source T E j) (hj' : source T (E+h) j) (hr : T.r i < T.r j) :
    2*horizon T E < horizon T (E-h) + horizon T (E+h) ∧
    virtualRange T E h = 2/(1/T.r i + 1/T.r j) := Eye.split hh hi hi' hj hj' hr

theorem single_point (E h a b c η : ℝ) (hh : 0 < h) (hac : c < a) :
    (∃ r z : ℝ, 0 < r ∧ |a-(z-(E-h))/r| ≤ η ∧
      |b-(z-E)/r| ≤ η ∧ |c-(z-(E+h))/r| ≤ η) ↔
    |a+c-2*b| / 4 ≤ η := Eye.tolerance hh hac

theorem warning (μ : Measure ℝ) [IsFiniteMeasure μ] :
    volume {t : ℝ | Tendsto (fun r : ℝ => μ.real (Metric.ball t r) / (2*r))
      (𝓝[>] 0) atTop} = 0 ∧
    ∀ g, Admissible g → Measure.map g ground = μ →
      ∀ t ∈ Ioo (0:ℝ) 800,
        (∃ d u : ℝ, 0 < u ∧ crosses g t d ∧ ∀ w > t, ¬ crosses g w (d+u)) →
        Tendsto (fun r : ℝ => μ.real (Metric.ball t r) / (2*r)) (𝓝[>] 0) atTop :=
  Jump.warning μ

theorem uniform (μ : Measure ℝ) (s K η : ℝ) (hs : s ∈ Ioo (200:ℝ) 400)
    (ho : s ∉ MountainPasses.exceptional μ) (hk : 0 < K) (he : 0 < η) :
    ∃ t > s, ∀ f, Jump.Control f K → Measure.map f ground = μ →
      ∀ d, crosses f s d → crosses f t ((1+η)*d) :=
  Jump.uniform μ hs ho hk he

theorem catalogue (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (f : Plane → ℝ) (hf : Admissible f) (hs : bestPass f = 400)
    (hx : ∀ d, ¬ crosses f 400 d) (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ StrictMono h ∧ h 0 = 0 ∧ h 400 = 400 ∧ h 800 = 800 ∧
      (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t-t| < ε) ∧
      Admissible (h ∘ f) ∧ bestPass (h ∘ f) = 400 ∧
      (∀ t d, crosses (h ∘ f) (h t) d ↔ crosses f t d) ∧
      (∀ d, ¬ crosses (h ∘ f) 400 d) ∧
      ∀ i, ∀ g, Admissible g → bestPass g = 400 → Measure.map g ground = μ i →
        ∀ C > (0:ℝ), ∀ a > (0:ℝ), ∃ δ ∈ Ioo 0 a,
          C * L g δ < L (h ∘ f) δ ∨ C * L (h ∘ f) δ < L g δ := by
  obtain ⟨h,H,r⟩ := Jump.relabelling μ hf hs hx he
  exact ⟨h,H.smooth,H.order,H.bottom,H.pass,H.top,r⟩

theorem template :
    Admissible (Last.raw 1) ∧ bestPass (Last.raw 1) = 400 ∧
    ∀ d, ¬ crosses (Last.raw 1) 400 d := Jump.witness

theorem continuous_case (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (ε : ℝ) (he : 0 < ε) :
    ContinuousOn (L (Last.raw 1)) (Ioi 0) ∧
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ StrictMono h ∧ h 0 = 0 ∧ h 400 = 400 ∧ h 800 = 800 ∧
      (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t-t| < ε) ∧
      Admissible (h ∘ Last.raw 1) ∧ bestPass (h ∘ Last.raw 1) = 400 ∧
      (∀ t d, crosses (h ∘ Last.raw 1) (h t) d ↔ crosses (Last.raw 1) t d) ∧
      400 ∉ floors (h ∘ Last.raw 1) ∧ ContinuousOn (L (h ∘ Last.raw 1)) (Ioi 0) ∧
      ∀ i, ∀ g, Admissible g → bestPass g = 400 → Measure.map g ground = μ i →
        Jump.separateOrders (h ∘ Last.raw 1) g := by
  obtain ⟨hf,h,H,r⟩ := Jump.every_height μ he
  exact ⟨hf,h,H.smooth,H.order,H.bottom,H.pass,H.top,r⟩

theorem whole_bands (f : Plane → ℝ) (hf : Admissible f) :
    ∃ g : Plane → ℝ, Admissible g ∧ bestPass g = 400 ∧ record g (Last.hill 0) ∧
      (∀ n ≥ 33, L g (markAt n) ∈ Icc (L f (markAt n)/8) (74*L f (markAt n))) ∧
      ∀ b > (1:ℝ), Tendsto (fun N : ℕ =>
        (((Finset.range N).filter fun i => ∃ δ ∈ Icc (markAt (i+33+1)) (markAt (i+33)),
          8*b*L g δ < L f δ ∨ 74*b*L f δ < L g δ).card : ℝ) / N)
        atTop (𝓝 0) := Bands.typical hf

theorem selected_floors (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (A : ℕ → Set ℝ) (hA : ∀ i, ∀ z < (400:ℝ), 0 < volume (Ioo z 400 ∩ A i))
    (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ StrictMono h ∧ h 0 = 0 ∧ h 400 = 400 ∧ h 800 = 800 ∧
      (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t-t| < ε) ∧
      Admissible (h ∘ Last.raw 1) ∧ bestPass (h ∘ Last.raw 1) = 400 ∧
      (∀ t d, crosses (h ∘ Last.raw 1) (h t) d ↔ crosses (Last.raw 1) t d) ∧
      400 ∉ floors (h ∘ Last.raw 1) ∧ ContinuousOn (L (h ∘ Last.raw 1)) (Ioi 0) ∧
      ∀ i, ∀ g, Admissible g → bestPass g = 400 → Measure.map g ground = μ i →
      ∀ z < (400:ℝ), ∀ C > (0:ℝ), ∃ s t, z < s ∧ s < t ∧ t < 400 ∧
        0 < volume (Ioo s t ∩ A i) ∧
        ((∀ w ∈ Ioo s t, C * L g (400-w) < L (h ∘ Last.raw 1) (400-w)) ∨
         (∀ w ∈ Ioo s t, C * L (h ∘ Last.raw 1) (400-w) < L g (400-w))) := by
  obtain ⟨_,h,H,r⟩ := Jump.every_height_on μ A hA he
  exact ⟨h,H.smooth,H.order,H.bottom,H.pass,H.top,r⟩

theorem prescribed (e : ℕ → ℕ) (lead : ℕ → Bool) :
    Tendsto (fun N : ℕ => ((∑ i ∈ Finset.range N, e i : ℕ) : ℝ)/N) atTop (𝓝 0) ↔
      ∃ f g : Plane → ℝ, blocked f ∧ blocked g ∧
        record f (Last.hill 0) ∧ record g (Last.hill 0) ∧
        (∀ i : ℕ, closeAt f g (markAt (33+2*i)) 64) ∧
        (∀ i : ℕ, 0 < e i →
          if lead i then
            64*(2:ℝ)^(e i)*L g (markAt (33+2*i+1)) ≤ L f (markAt (33+2*i+1))
          else
            64*(2:ℝ)^(e i)*L f (markAt (33+2*i+1)) ≤ L g (markAt (33+2*i+1))) ∧
        ∀ i : ℕ, ∀ δ ∈ Icc (markAt (33+2*(i+1))) (markAt (33+2*i)),
          closeAt f g δ (64*2^(if e i = 0 then 0 else e i+12)) := by
  simpa only [Last.alternatives,one_ne_zero,and_false,or_false,blocked] using
    Pattern.prescribed e lead

theorem same_positions :
    (∀ m : ℕ, Tendsto (fun N : ℕ =>
      ((∑ i ∈ Finset.range N, if (Nat.sqrt (i+1))^2 = i+1 then m else 0 : ℕ):ℝ)/N)
        atTop (𝓝 0)) ∧
    ¬ Tendsto (fun N : ℕ =>
      ((∑ i ∈ Finset.range N, if (Nat.sqrt (i+1))^2 = i+1 then Nat.sqrt (i+1) else 0 : ℕ):ℝ)/N)
        atTop (𝓝 0) := ⟨Pattern.fixed_request,Pattern.rising_request⟩

theorem chosen_curves (R : ℕ → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (R i) (Ioi 0)) (hm : ∀ i, AntitoneOn (R i) (Ioi 0))
    (hl : ∀ i, ∀ δ > 0, 4 ≤ R i δ)
    (hs : ∀ i, ∀ p > (0:ℝ), Tendsto (fun δ => δ^p * R i δ) (𝓝[>] 0) (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ StrictMono h ∧ h 0 = 0 ∧ h 400 = 400 ∧ h 800 = 800 ∧
      (∀ s, ε ≤ |s-400| → h s = s) ∧ (∀ s, |h s-s| < ε) ∧
      ∃ f, f = h ∘ Last.hill 0 ∧ Admissible f ∧ bestPass f = 400 ∧
        ContinuousOn (L f) (Ioi 0) ∧ crosses f 400 265 ∧
        (∀ i, ∀ η > (0:ℝ), ∃ g, replica f g (R i) η) ∧
        ∀ P : Finset Plane, ∀ A : Finset ℝ, 400 ∉ A →
          ∀ τ > (0:ℝ), ∃ η ∈ Ioo 0 τ, ∀ i, ∃ g, replica f g (R i) η ∧
            (∀ p ∈ P, g p = f p) ∧ (∀ a ∈ A, Water.Detour.dry g a = Water.Detour.dry f a) := by
  have hh (i : ℕ) : Collection.Target (R i) := ⟨hc i,hm i,hl i,hs i⟩
  obtain ⟨h,H,h₁,h₂,hf⟩ := Collection.common_reference hh he
  exact ⟨h,H.smooth,H.order,H.bottom,H.pass,H.top,h₁,h₂,_,rfl,hf.1,hf.2.1,hf.2.2.1,
    hf.2.2.2.1,hf.2.2.2.2,fun P A hA _ hτ => hf.tests P A hA hτ⟩

theorem spot_checks (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (P : Finset Plane) (A : Finset ℝ) (hA : 400 ∉ A) (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    Admissible (Last.hill 0) ∧ bestPass (Last.hill 0) = 400 ∧
    ContinuousOn (L (Last.hill 0)) (Ioi 0) ∧ crosses (Last.hill 0) 400 265 ∧
    ∃ g, Admissible g ∧ bestPass g = 400 ∧ record g (Last.hill 0) ∧
      ContinuousOn (L g) (Ioi 0) ∧ Last.link g 400 ∧ 400 ∉ floors g ∧
      (∀ p, |g p-Last.hill 0 p| < ε) ∧ (∀ p ∈ P, g p = Last.hill 0 p) ∧
      (∀ p ∈ P, ∀ y, g (p.1,y) = Last.hill 0 (p.1,y)) ∧
      (∀ p ∈ P, ∀ y, ∀ j : ℕ, iteratedFDeriv ℝ j g (p.1,y) =
        iteratedFDeriv ℝ j (Last.hill 0) (p.1,y)) ∧
      (∀ j ≤ m, ∀ p ∈ frame, ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j (Last.hill 0) p‖ < ε) ∧
      (∀ a : ℝ, ε ≤ |a-400| → Water.Detour.dry g a = Water.Detour.dry (Last.hill 0) a) ∧
      (∀ a ∈ A, Water.Detour.dry g a = Water.Detour.dry (Last.hill 0) a) ∧
      (∀ δ ≥ ε, L g δ = L (Last.hill 0) δ) ∧
      Tendsto (L g) (𝓝[>] 0) atTop ∧ Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0) :=
  Collection.finite_survey B hB P A hA m ε he

theorem slow_failure (μ : ℕ → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (A : ℕ → Set ℝ) (hA : ∀ i, ∀ z < (400:ℝ), 0 < volume (Ioo z 400 ∩ A i))
    (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (ε : ℝ) (he : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ StrictMono h ∧ h 0 = 0 ∧ h 400 = 400 ∧ h 800 = 800 ∧
      (∀ t, ε ≤ |t-400| → h t = t) ∧ (∀ t, |h t-t| < ε) ∧
      Admissible (h ∘ Last.raw 1) ∧ bestPass (h ∘ Last.raw 1) = 400 ∧
      (∀ t d, crosses (h ∘ Last.raw 1) (h t) d ↔ crosses (Last.raw 1) t d) ∧
      400 ∉ floors (h ∘ Last.raw 1) ∧ ContinuousOn (L (h ∘ Last.raw 1)) (Ioi 0) ∧
      Tendsto (L (h ∘ Last.raw 1)) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => L (h ∘ Last.raw 1) δ / B δ) (𝓝[>] 0) (𝓝 0) ∧
      ∀ i, ∀ g, Admissible g → bestPass g = 400 → Measure.map g ground = μ i →
      ∀ z < (400:ℝ), ∀ C > (0:ℝ), ∃ s t, z < s ∧ s < t ∧ t < 400 ∧
        0 < volume (Ioo s t ∩ A i) ∧
        ((∀ w ∈ Ioo s t, C * L g (400-w) < L (h ∘ Last.raw 1) (400-w)) ∨
         (∀ w ∈ Ioo s t, C * L (h ∘ Last.raw 1) (400-w) < L g (400-w))) := by
  obtain ⟨h,H,r⟩ := Collection.slow_escape μ A hA B hB he
  exact ⟨h,H.smooth,H.order,H.bottom,H.pass,H.top,r⟩

theorem actual_gradients (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop) :
    Admissible (Last.hill 0) ∧ bestPass (Last.hill 0) = 400 ∧
    ContinuousOn (L (Last.hill 0)) (Ioi 0) ∧ crosses (Last.hill 0) 400 265 ∧
    ∃ G : ℕ → Plane → ℝ, (∀ k, Admissible (G k) ∧ bestPass (G k) = 400 ∧
      record (G k) (Last.hill 0) ∧ ContinuousOn (L (G k)) (Ioi 0) ∧
      Last.link (G k) 400 ∧ 400 ∉ floors (G k) ∧
      Tendsto (L (G k)) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => L (G k) δ / B δ) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ j ≤ m, ∀ p ∈ frame,
        ‖iteratedFDeriv ℝ j (G k) p - iteratedFDeriv ℝ j (Last.hill 0) p‖ < ε) ∧
      (∀ x : ℝ, ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, G k (x,y) = Last.hill 0 (x,y) ∧
        ∀ j : ℕ, iteratedFDeriv ℝ j (G k) (x,y) = iteratedFDeriv ℝ j (Last.hill 0) (x,y)) ∧
      (∀ ε > (0:ℝ), ∀ᶠ k : ℕ in atTop, (∀ p, |G k p-Last.hill 0 p| < ε) ∧
        (∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry (Last.hill 0) a) ∧
        (∀ δ ≥ ε, L (G k) δ = L (Last.hill 0) δ)) :=
  Collection.smooth_limit B hB

theorem dry_limit (M : Set (ℝ × ℝ≥0)) (f g : Plane → ℝ)
    (hf : Admissible f) (hg : Admissible g) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 800)
    (hm : ∀ b ∈ M, volume (Water.Detour.dry f b.1 ∆ Water.Detour.dry g b.1)
      ≤ ENNReal.ofReal (b.2:ℝ))
    (ha : ∀ r > (0:ℝ), ∃ b ∈ M, |b.1-s| < r ∧ (b.2:ℝ) < r) :
    Water.Detour.dry f s = Water.Detour.dry g s :=
  Readings.recover hf hg hs ha hm

theorem budget_limit (T : Set ℝ) (f g : Plane → ℝ)
    (hf : Admissible f) (hg : Admissible g) (s d : ℝ)
    (ht : ∀ t ∈ T, crosses f t d ↔ crosses g t d)
    (ha : ∀ r > (0:ℝ), ∃ a ∈ T, s-r < a ∧ a ≤ s) :
    crosses f s d ↔ crosses g s d :=
  ⟨Readings.transfer hg ha ht,Readings.transfer hf ha (fun t hu => (ht t hu).symm)⟩

theorem decides (M : Set (ℝ × ℝ≥0)) (T : Set ℝ) (X : Finset ℝ)
    (m : ℕ) (ε : ℝ) (he : 0 < ε) (d : ℝ) (hd : crosses (Last.hill 0) 400 d) :
    matching M T X m ε d (Last.hill 0) ∧
    (((∀ r > (0:ℝ), ∃ b ∈ M, |b.1-400| < r ∧ (b.2:ℝ) < r) ∨
      (∀ r > (0:ℝ), ∃ a ∈ T, 400-r < a ∧ a ≤ 400)) ↔
      ∀ g, matching M T X m ε d g → ∃ D, crosses g 400 D) :=
  ⟨Readings.accepts_reference M T X m d he,Readings.criterion M T X m he hd⟩

theorem still_ambiguous (M : Set (ℝ × ℝ≥0)) (T : Set ℝ) (X : Finset ℝ)
    (m : ℕ) (ε : ℝ) (he : 0 < ε) (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (hm : ¬ ∀ r > (0:ℝ), ∃ b ∈ M, |b.1-400| < r ∧ (b.2:ℝ) < r)
    (ht : ¬ ∀ r > (0:ℝ), ∃ a ∈ T, 400-r < a ∧ a ≤ 400) :
    ∃ g, (∀ d : ℝ, matching M T X m ε d g) ∧
      ContinuousOn (L g) (Ioi 0) ∧ Last.link g 400 ∧ 400 ∉ floors g ∧
      Tendsto (L g) (𝓝[>] 0) atTop ∧
      Tendsto (fun δ => L g δ / B δ) (𝓝[>] 0) (𝓝 0) :=
  Readings.misses hm ht X m he hB

theorem random_choices (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop) :
    ∃ G : ℕ → Plane → ℝ, (∀ k, impassable B (G k)) ∧
    (∀ (S : Type) (M : Machine S) (n : ℕ) (s : S),
      ∀ᶠ k in atTop, run M (G k) n s = run M (Last.hill 0) n s) ∧
    (∀ (Ω S : Type) [MeasurableSpace Ω] (μ : Measure Ω) (M : Machine S) (i : Ω → S)
      (b : Bool) (p : ℝ≥0∞), p < μ (returns M i (Last.hill 0) b) →
        ∃ N : ℕ, p < μ (returns M i (Last.hill 0) b ∩ ⋂ k ≥ N, returns M i (G k) b)) :=
  Fieldwork.common_tail B hB

theorem success_bound (B : ℝ → ℝ) (hB : Tendsto B (𝓝[>] 0) atTop)
    (Ω S : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Machine S) (i : Ω → S)
    (hm : ∀ g, impassable B g → MeasurableSet (returns M i g false)) :
    crosses (Last.hill 0) 400 265 ∧
    (μ (returns M i (Last.hill 0) true) ≤ 1/2 ∨
      ∃ g, impassable B g ∧ μ (returns M i g false) < 1/2) :=
  Fieldwork.half (M := M) (init := i) (μ := μ) B hB hm

theorem fair_guess :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∀ (f : Plane → ℝ) (b : Bool),
      MeasurableSet (returns (fun s : Bool => Sum.inl s) id f b) ∧
      μ (returns (fun s : Bool => Sum.inl s) id f b) = 1/2 :=
  Fieldwork.attainable

theorem count_drops (f : Plane → ℝ) (hf : Admissible f) (δ : ℝ) (hd : 0 < δ) :
    budgeted f (800-bestPass f+δ) (everyDip f δ) ∧
    (∀ d, budgeted f (800-bestPass f+δ) d → everyDip f δ ≤ d) ∧
    L f δ ≤ everyDip f δ :=
  ⟨(Descent.attained_D hf hd).1,(Descent.attained_D hf hd).2,Descent.floor_le hf hd⟩

theorem dip_rate (f : Plane → ℝ) (hf : Admissible f) (p : ℝ) (hp : 0 < p) :
    Tendsto (fun δ : ℝ => δ^p * everyDip f δ) (𝓝[>] 0) (𝓝 0) :=
  Descent.subpower_D hf _ hp

theorem shorten_all (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ)
    (ha : 0 < a) (hu : a < 1/2) :
    ∃ C > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ d b, budgeted f b d →
      ∃ r, r ≤ C / δ^(2*a) ∧ budgeted f (b+δ/2) r := by
  obtain ⟨C,h,h'⟩ := Descent.shorten hf ha hu
  refine ⟨C,h,?_⟩
  filter_upwards [h'] with δ hδ
  intro d b hb
  obtain ⟨r,hr,he⟩ := hδ d b (Descent.fits_iff.mp hb)
  exact ⟨r,hr,Descent.fits_iff.mpr he⟩

theorem both_rates (R : ℝ → ℝ)
    (hr : ∀ p : ℝ, 0 < p → Tendsto (fun δ : ℝ => δ^p * R δ) (𝓝[>] 0) (𝓝 0)) :
    ∃ g, record g (Last.hill 0) ∧ blocked g ∧
      ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L g δ ∧ L g δ ≤ everyDip g δ := by
  obtain ⟨g,hg,ha,h⟩ := Descent.no_ceiling_D _ hr
  exact ⟨g,hg,by simpa [blocked,Last.alternatives] using ha,h⟩

theorem same_walks :
    ∃ f, Admissible f ∧ bestPass f = 400 ∧ record f (Last.hill 0) ∧
    Last.feasible f 400 ∧ ∃ d ≤ (267:ℝ), ∃ T : Trip frame P Q d,
    Within (fun t => f (T.go (d*((t+1)/2)))) 400 ∧
    (∀ δ > 0, everyDip f δ ≤ d) ∧
    ∀ R : ℝ → ℝ, (∀ p : ℝ, 0 < p → Tendsto (fun δ : ℝ => δ^p * R δ) (𝓝[>] 0) (𝓝 0)) →
    ∃ G : ℕ → Plane → ℝ,
      (∀ k, Admissible (G k) ∧ bestPass (G k) = 400 ∧ record f (G k) ∧
        (∀ a l, crosses f a l ↔ crosses (G k) a l) ∧
        (∀ t : ℝ, 400 ≤ G k (T.go t)) ∧ ¬ Last.feasible (G k) 400 ∧
        ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(1+|R δ|) < everyDip (G k) δ) ∧
      (∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ j ≤ m, ∀ p ∈ frame,
        ‖iteratedFDeriv ℝ j (G k) p - iteratedFDeriv ℝ j f p‖ < ε) ∧
      (∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x) ∧
      (∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
        ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a) :=
  Descent.agreed

theorem bill_test (f : Plane → ℝ) (G : ℕ → Plane → ℝ)
    (hx : ∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x)
    (hw : ∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
        ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a)
    (Ω S : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Machine S) (i : Ω → S)
    (hm : ∀ k, MeasurableSet (returns M i (G k) false)) :
    μ (returns M i f true) ≤ 1/2 ∨ ∀ᶠ k in atTop, μ (returns M i (G k) false) < 1/2 :=
  Descent.infer f G hx hw Ω S μ M i hm

theorem all_dry :
    ∃ d ≤ (264:ℝ), ∃ T : Trip frame P Q d,
    ∀ R : ℝ → ℝ, (∀ p : ℝ, 0 < p → Tendsto (fun δ : ℝ => δ^p * R δ) (𝓝[>] 0) (𝓝 0)) →
    ∃ (f : Plane → ℝ) (G : ℕ → Plane → ℝ),
    Admissible f ∧ bestPass f = 400 ∧ Last.feasible f 400 ∧
    Within (fun t => f (T.go (d*((t+1)/2)))) 400 ∧ (∀ δ > 0, everyDip f δ ≤ d) ∧
    (∀ k, Admissible (G k) ∧ bestPass (G k) = 400 ∧ record f (G k) ∧
      (∀ p, min (f p) 400 = min (G k p) 400) ∧
      (∀ a ≤ 400, Water.Detour.dry (G k) a = Water.Detour.dry f a) ∧
      (∀ a l, crosses f a l ↔ crosses (G k) a l) ∧
      (∀ t : ℝ, 400 ≤ G k (T.go t)) ∧ ¬ Last.feasible (G k) 400 ∧
      ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(1+|R δ|) < everyDip (G k) δ) ∧
    (∀ m : ℕ, ∀ ε > (0:ℝ), ∀ᶠ k in atTop, ∀ j ≤ m, ∀ p ∈ frame,
      ‖iteratedFDeriv ℝ j (G k) p - iteratedFDeriv ℝ j f p‖ < ε) ∧
    (∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x) ∧
    (∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
      ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a) :=
  Bank.outcome

theorem all_heights_test (f : Plane → ℝ) (G : ℕ → Plane → ℝ)
    (h400 : ∀ k, Water.Detour.dry (G k) 400 = Water.Detour.dry f 400)
    (hx : ∀ x : ℝ, ∀ᶠ k in atTop, readLine (G k) x = readLine f x)
    (hw : ∀ ε > (0:ℝ), ∀ᶠ k in atTop, (∀ p, |G k p - f p| < ε) ∧
        ∀ a, ε ≤ |a-400| → Water.Detour.dry (G k) a = Water.Detour.dry f a)
    (Ω A : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Bank.Meter A) (i : Ω → A)
    (hm : ∀ k, MeasurableSet (reports M i (G k) false)) :
    μ (reports M i f true) ≤ 1/2 ∨ ∀ᶠ k in atTop, μ (reports M i (G k) false) < 1/2 :=
  Bank.test f G h400 hx hw Ω A μ M i hm

theorem priced_walk (f : Plane → ℝ) (hf : Admissible f) (l : ℝ) (hl : 0 < l) :
    (∃ d b, cheapest f l d b) ∧
    (∀ d b, cheapest f l d b →
      (∀ t, budgeted f b t → d ≤ t) ∧ (∀ c, budgeted f c d → b ≤ c)) :=
  ⟨Price.exists_best hf hl,fun _ _ h => Price.tight hl h⟩

theorem tradeoff (f : Plane → ℝ) (l r : ℝ) (hl : 0 < l) (hr : l < r)
    (d b t c : ℝ) (h : cheapest f l d b) (h' : cheapest f r t c) :
    d ≤ t ∧ c ≤ b :=
  Price.trade hl hr h h'

theorem price_limit (f : Plane → ℝ) (hf : Admissible f) :
    (∀ p : ℝ, 0 < p → ∀ ε > (0:ℝ), ∀ᶠ l : ℝ in atTop, ∀ d b,
      cheapest f l d b → d ≤ d + l*(b-(800-bestPass f)) ∧
        d + l*(b-(800-bestPass f)) < ε * l^p) ∧
    (∀ᶠ l : ℝ in atTop, ∀ d b, cheapest f l d b →
      everyDip f ((l^((1:ℝ)/2))⁻¹) ≤ d ∧ d ≤ everyDip f l⁻¹ + 1) :=
  ⟨fun _ hp _ he => Price.small hf hp he,Price.bracket hf⟩

theorem priced_pair (R : ℝ → ℝ)
    (hR : ∀ p : ℝ, 0 < p → Tendsto (fun l : ℝ => R l/l^p) atTop (𝓝 0)) :
    ∃ f g, Admissible f ∧ Admissible g ∧ bestPass f = 400 ∧ bestPass g = 400 ∧
      record f g ∧ (∀ p, min (f p) 400 = min (g p) 400) ∧
      (∀ a ≤ 400, Water.Detour.dry g a = Water.Detour.dry f a) ∧
      (∀ a t, crosses f a t ↔ crosses g a t) ∧
      (∀ l > (0:ℝ), ∀ d b, cheapest f l d b → d ≤ 264) ∧
      ∀ C : ℝ, ∀ᶠ l : ℝ in atTop, ∀ d b, cheapest g l d b → C*(1+|R l|) < d :=
  Price.pair R hR

end DetourClaim
