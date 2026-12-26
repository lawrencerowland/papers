import Water

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ENNReal ContDiff NNReal
open Water

namespace WaterClaim

theorem downhill (f : Plane → ℝ) (h : Admissible f) :
    sInf {d | ∃ X Y, Walk X Y ∧ Within (fun t => f (X t,Y t)) d} =
      800 - bestPass f := Down.total_descent h

theorem reachable (f : Plane → ℝ) (h : Admissible f) (r : ℝ) (hr : 800 - bestPass f < r) :
    ∃ d < r, ∃ X Y, Walk X Y ∧ Within (fun t => f (X t,Y t)) d ∧
      (∃ k : ℝ≥0, LipschitzOnWith k (fun t => (X t,Y t)) times) ∧
      ∀ t ∈ times, (X t,Y t) ∈ Sard.inner := Down.almost h hr

theorem turning {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Set E) (ha : IsClosed A) :
    ∃ F : E → Plane → ℝ, ContDiff ℝ ∞ (fun p : E × Plane => F p.1 p.2) ∧
      (∀ u, (Admissible (F u) ∧ Last.link (F u) 400 ∧ bestPass (F u) = 400 ∧
        (∀ r, r ∈ floors (F u) ↔ r < 400 ∨ (r = 400 ∧ u ∈ A)) ∧
        (∀ d, Last.feasible (F u) d ↔ 400 < d ∨ (d = 400 ∧ u ∈ A))) ∧
        Last.same (F u) (Last.hill 0)) ∧
      ∀ u v, Measure.map (F u) ground = Measure.map (F v) ground ∧ Columns (F u) (F v) ∧
        Spiral.SameImages Wrap.box 800 1 (Wrap.profile3D (F u)) (Wrap.profile3D (F v)) :=
  Last.prescribed ha

theorem route_bound (f : Plane → ℝ) (C δ : ℝ) (hf : Admissible f) (hc : 0 < C)
    (hl : Detour.Axes (C^2) f) (hd : 0 < δ) :
    ∃ d, Detour.crosses f (bestPass f - δ) d ∧ Detour.LeastTime f (bestPass f - δ) d ∧
      ENNReal.ofReal d ≤ 8 + 4 * ENNReal.ofReal C *
        ∫⁻ h, (if h < bestPass f then ENNReal.ofReal (1/√(max δ (bestPass f - h))) else 0)
          ∂Measure.map f ground :=
  Detour.distance hf hc hl hd

theorem exact_if (f : Plane → ℝ) (hf : Admissible f)
    (hi : (∫⁻ h, Detour.weight 0 (bestPass f) h ∂Measure.map f ground) ≠ ⊤) :
    ∃ d, Detour.crosses f (bestPass f) d ∧ bestPass f ∈ floors f :=
  Detour.forced hf hi

theorem fixed_distance (μ : Measure ℝ) [IsFiniteMeasure μ] (C s : ℝ) :
    Tendsto (fun δ : ℝ => ENNReal.ofReal √δ * Detour.detour C δ s μ)
      (𝓝[>] 0) (𝓝 0) := Detour.fixed_law C s

theorem possible_passes :
    (∀ μ, BoxZero (choices μ)) ∧
    (∀ S : Set ℝ, IsCompact S → S.Nonempty → S ⊆ Ioo (0:ℝ) 800 → BoxZero S →
      ∃ μ, choices μ = S ∧ ∃ k : ℝ, 0 < k ∧ ∃ F : S → Plane → ℝ,
        (∀ r, Admissible (F r) ∧ Measure.map (F r) ground = μ ∧ bestPass (F r) = r.val ∧
          r.val ∈ floors (F r) ∧ Budgets (F r) r.val) ∧
        ∀ u v, Columns (F u) (F v) ∧
          Spiral.SameImages Wrap.box 800 k (Wrap.profile3D (F u)) (Wrap.profile3D (F v))) :=
  Wrap.all_directions_inverse

theorem finite_views (D : Finset ℂ) (hD : ∀ d ∈ D, d ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 800) :
    ∃ f g, Trade.Shared f g a b ∧ ∀ d ∈ D, ∀ p, Trade.chordLaw f d p = Trade.chordLaw g d p :=
  Trade.finite_survey D hD ha hab hb

theorem recover (f g : Plane → ℝ) (D : Set ℝ) (hf : Continuous f) (hg : Continuous g)
    (hi : D.Infinite) (he : ∀ p ∈ D, ∀ b, Scan.total f p b = Scan.total g p b) :
    EqOn f g frame := Scan.recovery hf hg hi he

theorem estimate (f g : Plane → ℝ) (D : Finset ℝ) (L : ℝ) (hf : Admissible f) (hg : Admissible g)
    (hL : 0 ≤ L) (h1 : Scan.Slope L f) (h2 : Scan.Slope L g) (hd : D.Nonempty)
    (hs : ∀ p ∈ D, ∀ b, Scan.total f p b = Scan.total g p b) :
    (∀ z ∈ frame, |f z - g z| ≤ 2097152*π*L/(D.card:ℝ)^2) ∧
      |bestPass f - bestPass g| ≤ 2097152*π*L/(D.card:ℝ)^2 :=
  Scan.finite_recovery hf hg hL h1 h2 hd hs

theorem order :
    ∃ L c C : ℝ, 0 < L ∧ 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      c/(n:ℝ)^2 ≤ sSup (Precision.fullGaps L n) ∧
      sSup (Precision.fullGaps L n) ≤ sSup (Precision.meanGaps L n) ∧
      sSup (Precision.meanGaps L n) ≤ C/(n:ℝ)^2 :=
  Precision.sharp_rate


theorem choose_answers (C F D J : Prop) :
    ((F → C) ∧ (D → C) ∧ (J → F ∧ D)) ↔
      ∃ u ∈ Icc (97:ℝ) 100,
        (400 ∈ floors (SixCases.landscape u) ↔ C) ∧
        (Thread.finiteAt (SixCases.landscape u) 400 ↔ F) ∧
        (Last.feasible (SixCases.landscape u) 400 ↔ D) ∧
        (Together.both (SixCases.landscape u) ↔ J) :=
  SixCases.exhaustive C F D J

theorem dial_reading :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => SixCases.landscape p.1 p.2) ∧
    (∀ u v, Last.same (SixCases.landscape u) (SixCases.landscape v)) ∧
    Echo.cutoff ∈ Ioo (99:ℝ) (199/2) ∧
    ∀ u, Admissible (SixCases.landscape u) ∧ Last.link (SixCases.landscape u) 400 ∧
      bestPass (SixCases.landscape u) = 400 ∧
      (400 ∈ floors (SixCases.landscape u) ↔ u ≤ 199/2) ∧
      (Thread.finiteAt (SixCases.landscape u) 400 ↔ u ∈ Ico (98:ℝ) (199/2)) ∧
      (Last.feasible (SixCases.landscape u) 400 ↔ u ≤ Echo.cutoff) ∧
      (Together.both (SixCases.landscape u) ↔ u ∈ Ioc (98:ℝ) Echo.cutoff) ∧
      (Thread.optimum (SixCases.landscape u) ↔ u ∈ Ioc (98:ℝ) Echo.cutoff) :=
  SixCases.six_results

theorem checked_cut :
    Echo.cutoff ∈ Ico (99.32937313:ℝ) 99.32937314 ∧
      1000 * Echo.radius Echo.cutoff ∈ Ioo (21.977500:ℝ) 21.977503 :=
  Calibrate.certified

theorem two_different_routes :
    (∃ X Y, Walk X Y ∧ (∀ t ∈ times, 400 ≤ SixCases.landscape 98 (X t,Y t)) ∧
      BoundedVariationOn (fun t => (X t,Y t)) times) ∧
    (∃ X Y, Walk X Y ∧ Within (fun t => SixCases.landscape 98 (X t,Y t)) 400) ∧
    ¬ (∃ X Y, Walk X Y ∧ Within (fun t => SixCases.landscape 98 (X t,Y t)) 400 ∧
       BoundedVariationOn (fun t => (X t,Y t)) times) :=
  FixedFloor.sixth

theorem strict_budget (f : Plane → ℝ) (h : Admissible f) (a d : ℝ) :
    (∃ b < d, ∃ X Y, Walk X Y ∧ (∀ t ∈ times, a ≤ f (X t,Y t)) ∧
      BoundedVariationOn (fun t => (X t,Y t)) times ∧ Within (fun t => f (X t,Y t)) b) ↔
    Thread.finiteAt f a ∧ 800 - bestPass f < d :=
  FixedFloor.fixed_floor h

theorem distance_test (f : Plane → ℝ) (h : Admissible f) (hs : bestPass f = 400)
    (hw : Thread.finiteAt f 400) :
    (∀ e > 0, ∃ d < 400+e, FixedFloor.paid f 400 d) ∧
    ((∃ R, ∀ e > 0, FixedFloor.limited f 400 (400+e) R) ↔ Together.both f) ∧
    (¬ Together.both f → ∀ R, ∃ e > 0, ∀ a ∈ Icc (400-e) 400, ∀ b ∈ Ioc 400 (400+e),
      ∃ r > R, IsLeast {z | FixedFloor.limited f a b z} r) :=
  FixedFloor.price_of_precision h hs hw

theorem sharp_distance :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ e ∈ Ico (0:ℝ) 1,
      max (√(1-Real.smoothTransition (99-u)))
        (if 0 < e then ((log (1/e))^((1:ℝ)/6))⁻¹ else 0) ∈ Ioc (0:ℝ) (1/512) →
      ∃ r, IsLeast {R | FixedFloor.limited (SixCases.landscape u) 400 (400+e) R} r ∧
        c / Fare.width u e ≤ r ∧ r ≤ C / Fare.width u e :=
  Fare.sharp

theorem marker :
    Fare.pin ∈ frame ∧ StrictMonoOn (fun u => SixCases.landscape u Fare.pin) (Icc (98:ℝ) 99) ∧
    ∃ L > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ v ∈ Icc (98:ℝ) 99,
      |SixCases.landscape u Fare.pin - SixCases.landscape v Fare.pin| ≤ Fare.vertical u v ∧
      Fare.vertical u v ≤ L * |SixCases.landscape u Fare.pin - SixCases.landscape v Fare.pin| :=
  Fare.one_spot

theorem physical_change :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ η > (0:ℝ), ∀ u ∈ Icc (98:ℝ) 99, ∀ e ∈ Ico (0:ℝ) 1,
      ∀ A ∈ Icc (Fare.excess u) (Fare.vertical u 98),
      max (√A) (Fare.slack e) ∈ Ioc 0 η →
      ∃ r, IsLeast {R | FixedFloor.limited (SixCases.landscape u) 400 (400+e) R} r ∧
        c / max (√A) (Fare.slack e) ≤ r ∧ r ≤ C / max (√A) (Fare.slack e) :=
  Fare.sharp_metres

theorem fixed_movie :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => Movie.film p.1 p.2) ∧
    (∀ t, Admissible (Movie.film t) ∧ Last.link (Movie.film t) 400 ∧
      bestPass (Movie.film t) = 400 ∧ Last.same (Movie.film t) (SixCases.landscape 99)) ∧
    (∀ b > (0:ℝ), ∀ C F D J : Prop, SixCases.possible C F D J ↔
      ∃ t ∈ Ioo (0:ℝ) b, SixCases.answers (Movie.film t) C F D J) ∧
    ∀ (A : Finset ℝ) (k : ℕ) (d : ℝ), 0 < d →
      ∃ b ∈ Ioo (0:ℝ) d, ∀ t ∈ Ioo (0:ℝ) b,
        Movie.near k d (Movie.film t) (Movie.film 0) ∧
        ∀ x ∈ A, ∀ y, Movie.film t (x,y) = Movie.film 0 (x,y) ∧
          ∀ n, iteratedFDeriv ℝ n (Movie.film t) (x,y) =
               iteratedFDeriv ℝ n (Movie.film 0) (x,y) :=
  Movie.whole_film

theorem all_survive (State Out : Type) (M : LocalView.Instrument State Out)
    (s : State) (n k : ℕ) (d : ℝ) (hd : 0 < d) :
    ∀ C F D J : Prop, SixCases.possible C F D J ↔
      ∃ t ∈ Ioo (0:ℝ) d, Movie.film t ≠ LocalView.reference ∧
        LocalView.faithful (Movie.film t) ∧ Movie.near k d (Movie.film t) LocalView.reference ∧
        LocalView.run M (Movie.film t) n s = LocalView.run M LocalView.reference n s ∧
        SixCases.answers (Movie.film t) C F D J :=
  Compass.no_budget M s n k hd

theorem spot_search :
    (∀ n, (Compass.batch n).card ≤ 20 ∧ ∀ p ∈ Compass.batch n, p ∈ frame) ∧
    (∀ t, Movie.film t ≠ LocalView.reference ↔
       ∃ n : ℕ, ∃ p ∈ Compass.batch n, Movie.film t p ≠ LocalView.reference p) ∧
    (∀ p, (Compass.after p).card ≤ 20 ∧ ∀ q ∈ Compass.after p, q ∈ frame) ∧
    ∀ t p, Movie.film t p ≠ LocalView.reference p → ∀ C F D J : Prop,
      SixCases.answers (Movie.film t) C F D J ↔
      SixCases.answers (SixCases.landscape
        (Compass.lookup (Compass.after p) (fun q => Movie.film t q.val))) C F D J :=
  Compass.once_found

theorem one_profile (p : ℝ → Plane)
    (h : ContinuousOn p (Icc (0:ℝ) 1)) (hi : MapsTo p (Icc (0:ℝ) 1) frame)
    (h₀ : p 0 = (0,0)) (he : ∀ d > (0:ℝ), ∃ r ∈ Ioo (0:ℝ) d, 0 < (p r).1)
    (t s : ℝ) :
    ((∃ d ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) d, Movie.film t (p r) = Movie.film s (p r)) ↔
      Compass.index t = Compass.index s) ∧
    ((∃ d ∈ Ioc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) d, Movie.film t (p r) = Movie.film s (p r)) →
      ∀ C F D J : Prop, SixCases.answers (Movie.film t) C F D J ↔
        SixCases.answers (Movie.film s) C F D J) :=
  Track.profile ⟨h,hi,h₀,he⟩ t s

theorem distinct_landscapes (C F D J : Prop) (h : SixCases.possible C F D J)
    (b : ℝ) (hb : 0 < b) :
    ∃ t ∈ Ioo (0:ℝ) b, ∃ s ∈ Ioo (0:ℝ) t,
      Movie.film t ≠ LocalView.reference ∧ Movie.film s ≠ LocalView.reference ∧
      (∃ q ∈ frame, Movie.film t q ≠ Movie.film s q) ∧
      (∃ d > (0:ℝ), ∀ q : Plane, q.1 < d → Movie.film t q = Movie.film s q) ∧
      Compass.index t = Compass.index s ∧
      SixCases.answers (Movie.film t) C F D J ∧ SixCases.answers (Movie.film s) C F D J :=
  Track.different_hills h hb

theorem successful_profile (X Y : ℝ → ℝ) (t s : ℝ) (hw : Walk X Y)
    (hd : ∀ r ∈ times, 400 ≤ Movie.film t (X r,Y r))
    (he : ∀ r ∈ times, Movie.film t (X r,Y r) = Movie.film s (X r,Y r)) :
    Compass.index t = Compass.index s ∧
    ∀ C F D J : Prop, SixCases.answers (Movie.film t) C F D J ↔
      SixCases.answers (Movie.film s) C F D J :=
  Track.on_foot hw hd he

theorem same_walker :
    ∃ p : ℝ → Plane,
    (Walk (fun x => (p x).1) (fun x => (p x).2) ∧ BoundedVariationOn p times ∧
      (∀ x ∈ times, 400 ≤ LocalView.reference (p x)) ∧ Within (LocalView.reference ∘ p) 400) ∧
    ∀ (State Out : Type) (M : LocalView.Instrument State Out) (s : State)
      (n k : ℕ) (A : Finset ℝ) (d : ℝ), 0 < d →
    ∀ D J : Prop, (J → D) ↔
      ∃ t ∈ Ioo (0:ℝ) d,
        Movie.film t ≠ LocalView.reference ∧ LocalView.faithful (Movie.film t) ∧
        Movie.near k d (Movie.film t) LocalView.reference ∧
        (∀ x ∈ A, LocalView.transect (Movie.film t) LocalView.reference x) ∧
        LocalView.run M (Movie.film t) n s = LocalView.run M LocalView.reference n s ∧
        ((∀ x ∈ times, 400 ≤ Movie.film t (p x)) ∧
          (∃ c < 400+d, Within (Movie.film t ∘ p) c) ∧
          (∀ x ∉ Ioo (0:ℝ) d, Movie.film t (p x) = LocalView.reference (p x))) ∧
        SixCases.answers (Movie.film t) True True D J :=
  Track.three_remain

theorem along_the_walk (X Y : ℝ → ℝ) (hw : Walk X Y) (p : Plane) :
    ∃ r ∈ times, ∃ q : ℝ → ℝ, (∀ z : ℝ, q z ∈ times) ∧
    ∃ read : ℝ → ℝ → ℝ, ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
      let z := Movie.film t (X r,Y r)
      let w := Movie.film t (X (q z),Y (q z))
      400 ≤ z → 400 ≤ w → read z w = Compass.index t ∧
      ∀ C F D J : Prop, SixCases.answers (Movie.film t) C F D J ↔
        SixCases.answers (SixCases.landscape (read z w)) C F D J :=
  Track.two_stops hw p

theorem two_more (p : Plane) (hp : 0 < p.1) :
    ∃ x ∈ Ioo (0:ℝ) (p.1/2), (x,0) ∈ frame ∧ ∃ y : ℝ → ℝ,
      (∀ z, y z ∈ Ioo (0:ℝ) (p.1/2) ∧ (y z,0) ∈ frame) ∧
      ∃ decode : ℝ → ℝ → ℝ, ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
        let z := Movie.film t (x,0)
        let w := Movie.film t (y z,0)
        (Compass.index t = decode z w ∨
          (199/2 < Compass.index t ∧ 199/2 < decode z w)) ∧
        ∀ C F D J : Prop, SixCases.answers (Movie.film t) C F D J ↔
          SixCases.answers (SixCases.landscape (decode z w)) C F D J :=
  Track.two_anywhere p hp

theorem one_more_insufficient (b : ℝ) (hb : 0 < b) :
    ∃ p ∈ frame, ∃ z < LocalView.reference p, ∀ x : ℝ,
      ∃ t ∈ Ioo (0:ℝ) b, ∃ s ∈ Ioo (0:ℝ) b,
        Movie.film t p = z ∧ Movie.film s p = z ∧
        (∀ y : ℝ, Movie.film t (x,y) = Movie.film s (x,y)) ∧
        400 ∈ floors (Movie.film t) ∧ Water.Thread.finiteAt (Movie.film t) 400 ∧
        400 ∉ floors (Movie.film s) :=
  Track.one_fails hb

theorem fixed_pair (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Track.Grid k ∧ Track.locationOK (p.1/2) k ∧ Track.locationOK (p.1/2) (k+Track.spacing) ∧
    ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
      (400 ∈ floors (Movie.film t) ↔ ∃ a b : ℝ,
        Track.reports k (Movie.film t (k⁻¹,0)) a ∧
        Track.reports (k+Track.spacing) (Movie.film t ((k+Track.spacing)⁻¹,0)) b ∧
        (16*a)^2+(16*b)^2 ≤ 1) :=
  Track.marked_pair p hp

theorem fixed_three (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Track.Grid k ∧ Track.locationOK (p.1/2) k ∧ Track.locationOK (p.1/2) (k+Track.spacing) ∧
      Track.locationOK (p.1/2) (k-Track.spacing) ∧
      ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
        let H := Movie.film t (k⁻¹,0)
        let G := Movie.film t ((k+Track.spacing)⁻¹,0)
        let J := Movie.film t ((k-Track.spacing)⁻¹,0)
        (400 ∈ floors (Movie.film t) ↔ Track.passes k H G) ∧
        (Compass.index t = Track.tripleDial k H G J ∨
          (199/2 < Compass.index t ∧ 199/2 < Track.tripleDial k H G J)) ∧
        ∀ C F D B : Prop, SixCases.answers (Movie.film t) C F D B ↔
          SixCases.answers (SixCases.landscape (Track.tripleDial k H G J)) C F D B :=
  Track.marked_three p hp

theorem just_add (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Track.Grid k ∧ Track.locationOK (p.1/2) k ∧ Track.locationOK (p.1/2) (k+Track.spacing) ∧
    ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
      let A := (Movie.film t (k⁻¹,0)-Last.foot k⁻¹)/Last.extra k⁻¹
      let B := (Movie.film t ((k+Track.spacing)⁻¹,0)-Last.foot (k+Track.spacing)⁻¹)/
        Last.extra (k+Track.spacing)⁻¹
      (400 ∈ floors (Movie.film t) ↔ 0 < A ∧ 0 < B ∧ 1 ≤ A+B) ∧
      (Compass.index t = 199/2 ↔ 0 < A ∧ 0 < B ∧ A+B = 1) :=
  Track.direct_heights p hp

theorem bare_and_full (k : ℝ) (hk : Track.Grid k) :
    ∃ u ∈ Ioc (199/2:ℝ) 100,
      Track.riseRatio k (SixCases.landscape u (k⁻¹,0)) = 1 ∧
      Track.riseRatio (k+Track.spacing) (SixCases.landscape u ((k+Track.spacing)⁻¹,0)) = 0 :=
  Track.missed_step hk

theorem same_total :
    ∃ p ∈ frame, ∃ z < LocalView.reference p, ∃ t : ℝ,
      Movie.film t p = z ∧ Compass.index t = 199/2 ∧ 400 ∈ floors (Movie.film t) ∧
      ∀ k : ℝ, Track.Grid k → 2048 < k →
        Track.locationOK (p.1/2) k ∧ Track.locationOK (p.1/2) (k+Track.spacing) ∧
        0 < Track.siteShare t k ∧ 0 < Track.siteShare t (k+Track.spacing) ∧
        Track.siteShare t k + Track.siteShare t (k+Track.spacing) = 1 ∧
        ∃ s : ℝ, Movie.film s p = z ∧ 400 ∉ floors (Movie.film s) ∧
          Track.siteShare s k = 1 ∧ Track.siteShare s (k+Track.spacing) = 0 :=
  Track.cannot_ignore_zero

theorem full_map_with_error :
    ∃ p ∈ frame, ∃ z < LocalView.reference p, ∃ t : ℝ,
      Movie.film t p = z ∧ Compass.index t = 199/2 ∧
      ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ s r : ℝ,
        Movie.film s p = z ∧ Movie.film r p = z ∧
        Compass.index s < 199/2 ∧ 199/2 < Compass.index r ∧
        Water.Thread.finiteAt (Movie.film s) 400 ∧ 400 ∉ floors (Movie.film r) ∧
        Movie.near n ε (Movie.film s) (Movie.film t) ∧ Movie.near n ε (Movie.film r) (Movie.film t) :=
  Track.map_can_fail

theorem marked_with_error (p : Plane) (hp : 0 < p.1) :
    ∃ k : ℝ, Track.Grid k ∧ Track.locationOK (p.1/2) k ∧ Track.locationOK (p.1/2) (k+Track.spacing) ∧
      ∀ m ∈ Ioc (0:ℝ) (1/2), 0 < Track.tolerance k m ∧
      ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
        (Compass.index t ≤ 199/2-m ∨ 199/2 < Compass.index t) →
      ∀ a b : ℝ, |a-Movie.film t (k⁻¹,0)| ≤ Track.tolerance k m →
        |b-Movie.film t ((k+Track.spacing)⁻¹,0)| ≤ Track.tolerance k m →
        (400 ∈ floors (Movie.film t) ↔
          1+((m/4)*Real.smoothTransition (m/4))/2 ≤ Track.riseRatio k a + Track.riseRatio (k+Track.spacing) b) :=
  Track.two_with_error p hp

theorem six_spots (p : Plane) (hp : 0 < p.1) :
    ∃ A : Finset Plane, A.card ≤ 6 ∧ (∀ q ∈ A, q ∈ frame ∧ q.1 ∈ Ioo 0 (p.1/2)) ∧
      ∃ readDial : ((q : Plane) → q ∈ A → ℝ) → ℝ, ∀ t : ℝ,
        Movie.film t p ≠ LocalView.reference p →
          readDial (fun q _ => Movie.film t q) = Compass.index t :=
  Track.six_spots p hp

theorem three_steps (p : Plane) (hp : 0 < p.1) :
    ∃ a ∈ frame, ∃ b ∈ frame, ∃ c : ℝ → ℝ → Plane,
      (∀ z w : ℝ, c z w ∈ frame) ∧
      ∃ getDial : ℝ → ℝ → ℝ → ℝ, ∀ t : ℝ, Movie.film t p ≠ LocalView.reference p →
        let z := Movie.film t a
        let w := Movie.film t b
        getDial z w (Movie.film t (c z w)) = Compass.index t :=
  Track.three_steps p hp

theorem two_can_miss :
    ∃ p ∈ frame, 0 < p.1 ∧ ∃ z < LocalView.reference p, ∀ (a : Plane) (b : ℝ → Plane),
      ∃ t s : ℝ, Movie.film t p = z ∧ Movie.film s p = z ∧
        Movie.film t a = Movie.film s a ∧
        Movie.film t (b (Movie.film t a)) = Movie.film s (b (Movie.film s a)) ∧
        Compass.index t ≠ Compass.index s ∧
        400 ∉ floors (Movie.film t) ∧ 400 ∉ floors (Movie.film s) :=
  Track.two_can_miss

theorem final_section :
    ∃ p ∈ frame, 0 < p.1 ∧ ∃ z < LocalView.reference p, ∀ (a : Plane) (next : ℝ → ℝ),
      ∃ t s : ℝ, Movie.film t p = z ∧ Movie.film s p = z ∧
        Movie.film t a = Movie.film s a ∧
        (∀ y : ℝ, Movie.film t (next (Movie.film t a),y) = Movie.film s (next (Movie.film s a),y)) ∧
        Compass.index t ≠ Compass.index s ∧
        400 ∉ floors (Movie.film t) ∧ 400 ∉ floors (Movie.film s) :=
  Track.last_column

theorem five_spots (p : Plane) (hp : 0 < p.1) :
    ∃ A : Finset Plane, A.card ≤ 5 ∧ (∀ q ∈ A, q ∈ frame ∧ q.1 ∈ Ioo 0 (p.1/2)) ∧
      ∃ decode : ((q : Plane) → q ∈ A → ℝ) → ℝ, ∀ t : ℝ,
        Movie.film t p ≠ LocalView.reference p →
          decode (fun q _ => Movie.film t q) = Compass.index t :=
  Track.five_spots p hp

theorem three_can_miss :
    ∃ p ∈ frame, 0 < p.1 ∧ ∀ a b c : Plane,
      ∃ t s : ℝ, Movie.film t p ≠ LocalView.reference p ∧ Movie.film s p ≠ LocalView.reference p ∧
        Movie.film t a = Movie.film s a ∧ Movie.film t b = Movie.film s b ∧
        Movie.film t c = Movie.film s c ∧ Compass.index t ≠ Compass.index s ∧
        400 ∉ floors (Movie.film t) ∧ 400 ∉ floors (Movie.film s) :=
  Track.three_can_miss

theorem crossing_pair_misses_length (d : ℝ) (hd : 0 < d) :
    ∃ p ∈ frame, p.1 ∈ Ioo (0:ℝ) d ∧ p.2 = 0 ∧
    ∀ k : ℝ, Track.Grid k → k⁻¹ < p.1/2 →
      ∃ t s : ℝ, Movie.film t p ≠ LocalView.reference p ∧
      Movie.film s p ≠ LocalView.reference p ∧
      (∀ y : ℝ, Movie.film t (k⁻¹,y) = Movie.film s (k⁻¹,y)) ∧
      (∀ y : ℝ, Movie.film t ((k+Track.spacing)⁻¹,y) = Movie.film s ((k+Track.spacing)⁻¹,y)) ∧
        400 ∈ floors (Movie.film t) ∧ 400 ∈ floors (Movie.film s) ∧
        ¬ Water.Thread.finiteAt (Movie.film t) 400 ∧ Water.Thread.finiteAt (Movie.film s) 400 :=
  Track.paired_cuts hd

open MountainPasses

theorem disc_downhill (f : ℂ → ℝ) (P Q : ℂ) (w : ℝ → ℝ) (hf : Regular w f)
    (hw : Modulus w) (hd : osgood w = ⊤) (hr : ∀ z ∈ sphere (0:ℂ) 1, f z ≤ 0)
    (hl : ∀ z ∈ inside, IsLocalMax f z → z = P ∨ z = Q)
    (hp : P ∈ inside) (hq : Q ∈ inside) (h0 : 0 < passHeight f P Q) :
    sInf (Down.bills disc f P Q) = f P - passHeight f P Q :=
  Down.disc_descent hf hw hd hr hl hp hq h0

theorem best_trace (w : ℝ → ℝ) (hw : Modulus w) (hd : osgood w = ⊤) :
    IsGreatest {c : ℝ | Water.Valid w c} (4/π) := Water.best_coefficient hw hd

theorem movement (w : ℝ → ℝ) (M R : ℝ) (hw : Modulus w) (hd : osgood w = ⊤)
    (hm : 1 ≤ M) (hr : 0 < R) (hr' : R ≤ 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (P Q : ℂ) (S : Set C(disc,ℝ)) (A : ℝ → ℝ),
      Water.Family w M R P Q S → Survey S A univ δ →
      ∀ F ∈ S, ∀ G ∈ S, |passMap P Q G-passMap P Q F| < π*M/J w δ :=
  uniform_rate hw hd hm hr hr'

theorem fixed_area (w : ℝ → ℝ) (M R : ℝ) (hw : Modulus w) (hd : osgood w = ⊤)
    (hm : 1 ≤ M) (hr : 0 < R) (hr' : R ≤ 1) (A : ℝ → ℝ) (η : ℝ) (he : 0 < η) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (P Q : ℂ) (S : Set C(disc,ℝ)),
      Water.Family w M R P Q S → Survey S A univ δ →
      ∀ F ∈ S, ∀ G ∈ S, |passMap P Q G-passMap P Q F| < η/J w δ :=
  fixed_report hw hd hm hr hr' A he

theorem interrogate {X : Type*} (S : Set X) (F : X → ℝ → ℝ) (s a : X → ℝ)
    (σ : ℝ → ℝ) (a₀ K H z : ℝ) (n : ℕ) (hs : Probe.Models S F s a σ a₀ K H)
    (hp : 0 < a₀) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i ∧ r i ≤ H)
    (ht : ∀ i, 32*K*(r i)*σ (√(r i))/a₀ ≤ r (i+1))
    (hb : ∀ x ∈ S, s x ∈ Icc z (z+r 0)) :
    Probe.Resolves S F s (r n) (6*n) :=
  Probe.adaptive hs hp r hr ht hb n

theorem missed :
    ∃ K γ C : ℝ, 1 ≤ K ∧ 0 < γ ∧ 1 ≤ C ∧
      ∀ {σ : ℝ → ℝ}, Modulus σ → ∀ n : ℕ, ∀ p : Probe.Plan n,
        ∃ f g : ℂ → ℝ, Hills.Controlled σ K γ f ∧ Hills.Controlled σ K γ g ∧
          p.agree (dry f) (dry g) ∧
          passHeight g Hills.peak (-Hills.peak)-passHeight f Hills.peak (-Hills.peak) =
            4*Hills.widths σ C (n+1) ∧ 0 < Hills.widths σ C (n+1) :=
  Hills.adaptive_lower
end WaterClaim
