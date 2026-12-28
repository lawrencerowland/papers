import Grooves

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map Route
open Detours.Descent (Account)
open Landscape Grooves
open Grooves.Sharp Grooves.Budgets
namespace Paper

theorem common_price (δ M : ℝ) (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ f g : Plane → ℝ,
    (f ≠ g ∧ Admissible f ∧ Admissible g ∧ bestPass f = 400 ∧ bestPass g = 400 ∧
      Measure.map f ground = Measure.map g ground ∧
      (∀ x ∈ strip, Measure.map (fun y => f (x,y)) (volume.restrict strip) =
        Measure.map (fun y => g (x,y)) (volume.restrict strip)) ∧
      (∀ x ∈ strip, columnValues f x = columnValues g x) ∧
      (∀ x ∈ strip, sSup (columnValues f x) = sSup (columnValues g x)) ∧
      (∀ N d b, fitsR N f d b ↔ fitsR N g d b) ∧
      (∀ N b, (∃ d, fitsR N f d b) ↔ 400 ≤ b) ∧
      (∀ N b, (∃ d, fitsR N g d b) ↔ 400 ≤ b)) ∧
    (∀ p, |f p - g p| ≤ δ) ∧
    ∀ N, 400 + M < sInf {b | ∃ d, ∃ T : Journey N P Q d,
      ∀ u ∈ ({f,g} : TerrainSet), climbsAtMost u T b} :=
  Grooves.unbounded δ M hδ hM

theorem feasible (f g : Plane → ℝ) (h : Matched f g) :
    ∃ b, ∀ N, ∃ T : Journey N P Q 8, ∀ u ∈ ({f,g} : TerrainSet), climbsAtMost u T b :=
  Grooves.some_walk h

theorem many_small_dips :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ 12) ∧
      ∀ N, 1599.99 ≤ price N f g :=
  Grooves.hundred_price

theorem one_centimetre :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ 0.01) ∧
      ∀ N, 1400.01 ≤ price N f g :=
  Grooves.Sharp.centimetre

theorem definite_route (N : Ruler) :
    ∃ T : Journey N P Q 8, ∀ f L, Admissible f →
      (0 ≤ L ∧ ∀ p ∈ frame, ∀ q ∈ frame, |f p-f q| ≤ L*euclidean.step p q) →
      climbsAtMost f T L :=
  Grooves.fixed_cap N

theorem under_cap (N : Ruler) (L : ℝ) (F : TerrainSet) (hF : F.Finite)
    (ha : ∀ u ∈ F, Admissible u ∧ SlopeCap u L) :
    ∃ b < L, ∃ T : Journey N P Q 8, ∀ u ∈ F, climbsAtMost u T b :=
  Grooves.finite_saving N hF ha

theorem not_attained (N : Ruler) (L : ℝ) (f g : Plane → ℝ)
    (hm : Matched f g) (hf : SlopeCap f L) (hg : SlopeCap g L) :
    price N f g < L :=
  Grooves.strict_bound hm hf hg N

theorem linear_growth :
    ∃ C : ℝ, 0 < C ∧ ∀ δ > (0:ℝ), ∀ L > C, ∃ f g : Plane → ℝ,
      Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧ (∀ p, |f p-g p| ≤ δ) ∧
      ∀ N, 400+(L-C)/(100*π) < price N f g ∧ price N f g < L :=
  Grooves.Linear.growth

theorem feasible_cap (L : ℝ) (f : Plane → ℝ) (hf : Admissible f) (hc : SlopeCap f L) :
    800 < L :=
  Grooves.Sharp.necessary hf hc

theorem clearance (L c x y V u v : ℝ) (hL : 800 < L) (hc : 400 ≤ c)
    (hx : |x| ≤ 1) (hd : c*|x| ≤ V) (hy : |y| ≤ (401-V)/(0.8*L))
    (hu : |u| = 1) (hv : |v| = 1) :
    L*(1-√((x-u)^2+(y-v)^2)) < c*|x| :=
  Grooves.Sharp.clearance hL hc hx hd hy hu hv

theorem geometry_to_price (f : Plane → ℝ) (L η : ℝ) (he : 0 < η)
    (hm : Matched f (turn f)) (C : Grooves.Sharp.Core f (turn f) L η)
    (J : Grooves.Sharp.Link f (turn f) η C.s C.R) (N : Ruler) :
    L-11*η ≤ price N f (turn f) :=
  Grooves.Sharp.lower he hm C J N

theorem exact_supremum (N : Ruler) (L δ : ℝ) (hL : 800 < L) (hδ : 0 < δ) :
    IsLUB {c | ∃ f g : Plane → ℝ, Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧
      (∀ p, |f p-g p| ≤ δ) ∧ price N f g = c} L :=
  Grooves.Sharp.exact_cap N L δ hL hδ

theorem all_rulers (L δ ε : ℝ) (hL : 800 < L) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ f g : Plane → ℝ, Matched f g ∧ SlopeCap f L ∧ SlopeCap g L ∧
      (∀ p, |f p-g p| ≤ δ) ∧ ∀ N, L-ε < price N f g ∧ price N f g < L :=
  Grooves.Sharp.simultaneous L δ ε hL hδ hε

theorem rulers_agree (R S : Ruler) (f g : Plane → ℝ) :
    price R f g = price S f g :=
  Grooves.Sharp.ruler_independent R S f g

theorem grid_and_slack (δ ε M : ℝ) (hd : 0 < δ) (he : 0 < ε) (hm : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ δ) ∧
      (∀ d b, fitsR coordinate f d b ↔ 4 ≤ d ∧ 400 ≤ b) ∧
      ∀ R : Ruler, fitsR R f (R.step P Q+ε) 400 ∧
        fitsR R g (R.step P Q+ε) 400 ∧ 400+M < price R f g :=
  Grooves.Sharp.grid_examples δ ε M hd he hm

theorem straight_price (f g : Plane → ℝ) (h : Matched f g) (b : ℝ)
    (hd : fitsR euclidean f (euclidean.step P Q) b) (R : Ruler) :
    price R f g ≤ b :=
  Grooves.Sharp.diagonal_cost f g h b hd R

theorem exact_and_cheap (N : Ruler) (hn : ¬ ∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag)
    (f g : Plane → ℝ) (h : Matched f g) (hd : fitsR N f (N.step P Q) 400) (R : Ruler) :
    price R f g = 400 :=
  Grooves.Sharp.exact_route N hn f g h hd R

theorem fixed_euclidean (f₀ : Plane → ℝ) (hf : Admissible f₀) :
    ∃ B : ℝ, ∀ f g, Matched f g →
      (∀ d b, fitsR euclidean f d b ↔ fitsR euclidean f₀ d b) →
      ∀ R, price R f g ≤ B :=
  Grooves.Sharp.fixed_euclidean f₀ hf

theorem flat_records (N : Ruler) (hn : ∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag)
    (δ ε M : ℝ) (hd : 0 < δ) (he : 0 < ε) (hm : 0 ≤ M) :
    ∃ f g : Plane → ℝ, Matched f g ∧ (∀ p, |f p-g p| ≤ δ) ∧
      (∀ d b, fitsR N f d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      ∀ R : Ruler, fitsR R f (R.step P Q+ε) 400 ∧
        fitsR R g (R.step P Q+ε) 400 ∧ 400+M < price R f g :=
  Grooves.Sharp.flat_examples N hn δ ε M hd he hm

theorem record_test (N : Ruler) :
    (∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag) ↔
      ∃ f₀ : Plane → ℝ, Admissible f₀ ∧ ∀ M : ℝ,
        ∃ f g : Plane → ℝ, Matched f g ∧
          (∀ d b, fitsR N f d b ↔ fitsR N f₀ d b) ∧ M < price N f g :=
  Grooves.Sharp.dichotomy N

theorem vanishing_cuts :
    ∃ (h : Plane → ℝ) (f g : ℕ → Plane → ℝ),
      Admissible h ∧ bestPass h = 400 ∧
      (∀ N, price N h h = 400) ∧
      (∀ N d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      (∀ n, Matched (f n) (g n) ∧
        (∀ p, h p-f n p ∈ Icc 0 (1/((n:ℝ)+1)) ∧ h p-g n p ∈ Icc 0 (1/((n:ℝ)+1))) ∧
        (∀ R : Ruler, 400+(n:ℝ) < price R (f n) (g n) ∧
          fitsR R (f n) (R.step P Q+1/((n:ℝ)+1)) 400) ∧
        ∀ d b, fitsR coordinate (f n) d b ↔ fitsR coordinate h d b) ∧
      (∀ N : Ruler, (∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag) →
        ∀ᶠ n in atTop, ∀ d b, fitsR N (f n) d b ↔ fitsR N h d b) ∧
      ∀ S : Set (Ruler × ℝ × ℝ), S.Finite → ∀ᶠ n in atTop, ∀ q ∈ S,
        fitsR q.1 (f n) q.2.1 q.2.2 ↔ 400 ≤ q.2.2 ∧
          (q.1.step P Q < q.2.1 ∨ (q.1.step P Q = q.2.1 ∧
            ∃ e ∈ Ioc (0:ℝ) 1, q.1.norm (1+e) (1-e) = q.1.diag)) :=
  Grooves.Sharp.sequence_example

theorem missing_record (N : Ruler) (hn : ¬ ∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag)
    (u : Plane → ℝ) (h : Admissible u) :
    ¬ ∀ d b, fitsR N u d b ↔ 400 ≤ b ∧
      (N.step P Q < d ∨ (N.step P Q = d ∧ ∃ e ∈ Ioc (0:ℝ) 1, N.norm (1+e) (1-e) = N.diag)) :=
  Grooves.Sharp.not_a_record hn u h

theorem whole_record (N : Ruler) (f g h : Plane → ℝ) (r : ℝ) (hm : Matched f g)
    (hr : 0 ≤ r) (hc : fitsR N f (N.step P Q+r) 400)
    (hh : ∀ d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) :
    budgetRegion N f = budgetRegion N g ∧ budgetRegion N f ⊆ budgetRegion N h ∧
    (∀ d b, fitsR N h d b → fitsR N f (d+r) b) ∧
    EMetric.hausdorffEdist (budgetRegion N f) (budgetRegion N h) ≤ ENNReal.ofReal r ∧
    (∀ b : ℝ, 400 ≤ b → sInf {d | fitsR N f d b} ∈ Icc (N.step P Q) (N.step P Q+r)) ∧
    ∀ F : ℝ × ℝ → ℝ, Monotone F →
      sInf (F '' budgetRegion N h) = F (N.step P Q,400) ∧
      sInf (F '' budgetRegion N f) ∈ Icc (F (N.step P Q,400)) (F (N.step P Q+r,400)) ∧
      ((∀ d b t : ℝ, 0 ≤ t → F (d+t,b) ≤ F (d,b)+t) →
        sInf (F '' budgetRegion N f) ≤ sInf (F '' budgetRegion N h) + r) :=
  Grooves.Sharp.record_bounds hm hr hc hh

theorem instability :
    ∃ (h : Plane → ℝ) (f g : ℕ → Plane → ℝ),
      Admissible h ∧ bestPass h = 400 ∧ (∀ N, price N h h = 400) ∧
      (∀ N d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      ∀ n, Matched (f n) (g n) ∧
        (∀ p, h p-f n p ∈ Icc 0 (1/((n:ℝ)+1)) ∧ h p-g n p ∈ Icc 0 (1/((n:ℝ)+1))) ∧
        ∀ N : Ruler, 400+(n:ℝ) < price N (f n) (g n) ∧
          budgetRegion N (f n) = budgetRegion N (g n) ∧ budgetRegion N (f n) ⊆ budgetRegion N h ∧
          (∀ d b, fitsR N h d b → fitsR N (f n) (d+1/((n:ℝ)+1)) b) ∧
          EMetric.hausdorffEdist (budgetRegion N (f n)) (budgetRegion N h) ≤ ENNReal.ofReal (1/((n:ℝ)+1)) ∧
          (∀ b : ℝ, 400 ≤ b →
            leastDistance (budgetRegion N (f n)) b ∈ Icc (N.step P Q) (N.step P Q+1/((n:ℝ)+1))) ∧
          ∀ F : ℝ × ℝ → ℝ, Monotone F →
            value (budgetRegion N h) F = F (N.step P Q,400) ∧
            value (budgetRegion N (f n)) F ∈
              Icc (F (N.step P Q,400)) (F (N.step P Q+1/((n:ℝ)+1),400)) ∧
            (horizontalGrowth F → value (budgetRegion N (f n)) F ≤ value (budgetRegion N h) F + 1/((n:ℝ)+1)) :=
  Grooves.Sharp.robust_instability

theorem slope_budget (N R : Ruler) (f g : Plane → ℝ) (d b s : ℝ)
    (hm : Matched f g) (hf : fitsR N f d b) (hs : 0 ≤ s)
    (he : ∀ x ∈ frame, ∀ y ∈ frame, |(g x-f x)-(g y-f y)| ≤ s * N.step x y) :
    400 ≤ price R f g ∧ price R f g ≤ b + s*d/2 :=
  Grooves.Sharp.difference_bound N R f g d b s hm hf hs he

theorem controlled :
    ∃ (h : Plane → ℝ) (C : ℝ),
      Admissible h ∧ bestPass h = 400 ∧ (∀ N, price N h h = 400) ∧
      (∀ N d b, fitsR N h d b ↔ N.step P Q ≤ d ∧ 400 ≤ b) ∧
      800 < C ∧ SlopeCap h C ∧
      ∀ M : ℕ → ℝ, (∀ n, 0 ≤ M n) →
        ∃ f g : ℕ → Plane → ℝ, ∀ n,
          Matched (f n) (g n) ∧
          (∀ p, h p-f n p ∈ Icc 0 (1/((n:ℝ)+1)) ∧ h p-g n p ∈ Icc 0 (1/((n:ℝ)+1))) ∧
          SlopeCap (f n) (C + 100*π*M n) ∧ SlopeCap (g n) (C + 100*π*M n) ∧
          (∀ N : Ruler, 400 + M n < price N (f n) (g n) ∧
            fitsR N (f n) (N.step P Q+1/((n:ℝ)+1)) 400) ∧
          ∀ (N : Ruler) (e : ℝ), 1/((n:ℝ)+1)/2 ≤ e → N.norm (1+e) (1-e) = N.diag →
            ∀ d b, fitsR N (f n) d b ↔ N.step P Q ≤ d ∧ 400 ≤ b :=
  Grooves.Sharp.controlled_sequence

theorem switch_paths (f g : Plane → ℝ) (L d b : ℝ)
    (T U : Journey euclidean P Q d) (hf : Admissible f) (hg : Admissible g)
    (hc : SlopeCap f L) (hk : SlopeCap g L)
    (hT : Account (f ∘ T.go) 0 d b) (hU : Account (g ∘ U.go) 0 d b) :
    ∃ t : ℝ, ∃ ht : t ∈ Icc 0 d,
      Splice.via T U ht (√(d^2-8)) {f,g} (b/2+L*d/4+L*√(d^2-8)/2) ∨
      Splice.via U T ht (√(d^2-8)) {f,g} (b/2+L*d/4+L*√(d^2-8)/2) :=
  Grooves.Sharp.Splice.switch_witness T U hf hg hc hk hT hU

theorem single_switch (f g : Plane → ℝ) (L d b : ℝ) (hf : Admissible f) (hg : Admissible g)
    (hc : SlopeCap f L) (hk : SlopeCap g L)
    (h1 : fitsR euclidean f d b) (h2 : fitsR euclidean g d b) :
    ∃ T : Journey euclidean P Q (d+√(d^2-8)),
      ∀ u ∈ ({f,g} : TerrainSet), climbsAtMost u T (b/2+L*d/4+L*√(d^2-8)/2) :=
  Grooves.Sharp.Splice.one_switch hf hg hc hk h1 h2

theorem switch_limit (L : ℝ) (F G : ℕ → Plane → ℝ) (d : ℕ → ℝ) (hL : 800 < L)
    (hd : Tendsto d atTop (𝓝 (euclidean.step P Q)))
    (hh : ∀ n, Matched (F n) (G n) ∧ SlopeCap (F n) L ∧ SlopeCap (G n) L ∧
      fitsR euclidean (F n) (d n) 400) :
    200+L*√2/2 < L ∧ ∀ y : ℝ, 200+L*√2/2 < y →
      ∀ᶠ n in atTop, ∀ R : Ruler, price R (F n) (G n) < y :=
  Grooves.Sharp.Splice.near_diagonal hL hd hh

theorem one_metre (f g : Plane → ℝ) (hm : Matched f g)
    (hf : SlopeCap f 1000) (hg : SlopeCap g 1000)
    (hd : fitsR euclidean f (euclidean.step P Q+1/1000) 400) (N : Ruler) :
    price N f g < 945 :=
  Grooves.Sharp.Splice.metre hm hf hg hd N

end Paper
