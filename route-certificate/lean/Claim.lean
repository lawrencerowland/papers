import Certificate

noncomputable section
open Set MeasureTheory TwoSummits Paired Paired.Sard Water Water.Detour Climb.Map
open Route Route.Design Route.Bands
open scoped ENNReal
namespace RouteClaim

variable {ι : Type} {S : Finset ι} {d l u w : ι → ℝ} {i : ι}
variable {M R b α β A B m L c v : ℝ} {n k t : ℕ}
variable {F : Menu} {x : Pair} {q : Shop} {g : Fee} {N : Ruler} {f h : Plane → ℝ}

theorem exact_risk (hM : 0 < M) (hr : 1 ≤ R) (h : ∀ i ∈ S, l i ≤ u i) :
    (∃ i ∈ S, 400 ≤ b ∧ l i ≤ b ∧ R*d i < M ∧
      ∀ j ∈ S, d j ≤ R*d i → b < u j) ↔
      400 ≤ b ∧ ¬solution S d l u M R b :=
  risk_iff.symm.trans (risk_criterion hM hr h)

theorem needed [DecidableEq ι] (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hh : ∀ i ∈ S, l i ≤ u i) (M b : ℝ) :
    (∀ a, possible S l u a → b ∉ after S (threats S d l u M R b) d l u a M R) ∧
    ∀ policy : (ι → ℝ) → Finset ι,
      (∀ a, possible S l u a → b ∉ after S (policy a) d l u a M R) →
      (threats S d l u M R b).card ≤ (policy u).card :=
  count_exact hr hd hh M b

theorem one_reading [DecidableEq ι] (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hh : ∀ i ∈ S, l i ≤ u i) (M : ℝ) (i : ι) :
    IsLeast {v | ∃ a, possible S l u a ∧
      volume.real (risk S d l u M R) - volume.real (after S {i} d l u a M R) = v}
      (volume.real (exclusive S d l u M R i)) :=
  single_gain hr hd hh M i

theorem sequence (hr : 1 ≤ R) (hd : ∀ i ∈ S, 0 < d i)
    (hw : ∀ i ∈ S, 0 ≤ w i) (M : ℝ) :
    ∃ P, spaced S d R M P ∧ (∀ Q, spaced S d R M Q → (Q.map w).sum ≤ (P.map w).sum) ∧
    IsGreatest {v | ∃ l, (∀ i ∈ S, 400 ≤ l i) ∧
      volume.real (risk S d l (fun i => l i + w i) M R) = v} (P.map w).sum :=
  chain_law hr hd hw M

theorem worst (ha : 0 < α) (hM : 0 < M) (hr : 1 < R)
    (lo : m*R^k < M) (hi : M ≤ m*R^(k+1)) :
    IsLUB (losses α m M R) (2*α*(∑ i ∈ Finset.range k, M/R^(i+1))) :=
  Bands.sharp ha hM hr lo hi

theorem planner (ha : 0 < α) (hs : PricesUpTo F (1/α) q)
    (h : Floor F b α (1/α) L) (size : k < 2^t) (hr : 1 < R)
    (hm : ∀ x ∈ F, m ≤ x.1) (wide : M ≤ m*R^(k+1)) (home : ready F b α M)
    (off : b ∉ sweep M R k (band F α)) :
    passes q b α M R k t ∧ Guarded F b α (1/α) R (reply q b α M R k t) :=
  off_bands ha hs h size (zero_lt_one.trans hr) hm wide home off

theorem range (hf : Admissible f) (ha : 0 < α) (hm : 0 < M) (hr : 1 < R)
    (size : k < 2^t) :
    volume (uncertain N f α M R k t) ≠ ∞ ∧
    volume.real (uncertain N f α M R k t) ≤ 2*α*M+4*α*(∑ i ∈ Finset.range k, M/R^(i+1)) :=
  estimate N hf ha hm (zero_lt_one.trans hr) size

theorem walk (hf : Admissible f) (hm : fitsR N f M b)
    (hβ : β ∈ Ioc (0:ℝ) α) (hh : Admissible h) (hd : Drift N f h (2*β))
    (hs : PricesUpTo (routes N h) (1/β) q)
    (size : k < 2^t) (hr : 1 < R) (wide : M ≤ 2*N.diag*R^(k+1))
    (off : b ∉ cover N f α M R k) :
    passes q b β M R k t ∧
    ∃ T : Journey N P Q (reply q b β M R k t).1, climbsAtMost h T (reply q b β M R k t).2 ∧
      ∀ g, Admissible g → Drift N h g (2*β) → climbsAtMost g T b ∧
        ∀ e, ∀ U : Journey N P Q e, climbsAtMost g U b → (reply q b β M R k t).1 ≤ R*e :=
  recommend hf hm hβ hh hd hs size (zero_lt_one.trans hr) wide off

theorem criterion (hf : Admissible f) (hm : fitsR N f M b) (hb : 0 < b) (ht : b < 800) :
    (Regular N f b ↔ StableSurveys N f b M) ∧
    (Regular N f b ↔ ∀ R > 1, ∃ s > 0, CommonWalk N f b R s) ∧
    (Regular N f b ↔ NearbyLengths N f b) :=
  genuine_criterion hf hm hb ht

theorem countable (hf : Admissible f) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ b ∉ E, ∀ (H : Ruler) (v : ℝ), fitsR H f v b →
    ∀ R > 1, ∃ η > 0, ∀ N, ∀ α ∈ Ioc (0:ℝ) η, SurveyWorks N f b (2*v) R α :=
  almost_all hf

theorem growth (hn : 0 < n) (he : c ∈ Icc (0:ℝ) 1)
    (hb : b < 412+c) (hp : fitsR N (Gate.terrain n c) v b) :
    1.6*n+2.6 ≤ v :=
  Gate.long hn he hb hp

theorem lower_order (hr : 1 < R) :
    ∃ f, Admissible f ∧ bestPass f = 400 ∧ (∀ N, ∃ v, fitsR N f v 400) ∧
    ∃ κ > 0, ∀ α ∈ Ioc (0:ℝ) 1, ∀ N : Ruler, ∀ k t : ℕ,
      k < 2^t → 4 ≤ 2*N.diag*R^(k+1) →
      Ico (412:ℝ) (412+κ*α) ⊆ uncertain N f α 4 R k t ∧
      κ*α ≤ volume.real (uncertain N f α 4 R k t) ∧
      volume.real (uncertain N f α 4 R k t) ≤ 2*α*4+4*α*total 4 R k :=
  same_order hr

theorem sites (hr : 1 < R) :
    ∃ f, Admissible f ∧ bestPass f = 400 ∧
      (∀ N, (∃ v, fitsR N f v 400) ∧ shortestR N f 412 (2*N.diag)) ∧
      ∀ A : Set Plane, A.Finite → ∀ m : ℕ, ∀ ρ > 0,
        ∃ g, Admissible g ∧ bestPass g = 400 ∧
          (∀ p ∈ A, g p = f p ∧ ∀ j, iteratedFDeriv ℝ j g p = iteratedFDeriv ℝ j f p) ∧
          Water.Movie.near m ρ g f ∧
          ∀ N, Drift N f g ρ ∧ (∃ v, fitsR N g v 400) ∧
            (∃ e, shortestR N g 412 e ∧ R*(2*N.diag) < e) :=
  Gate.Sample.point_limit hr

theorem two_tests (hg : Monotone g) (hz : g b = 0) (hr : 1 ≤ R) (hl : 0 ≤ L)
    (hq : Quote F (test g 0) L) (hx : Reports F (test g ((R-1)*L)) b x) :
    (x.2 ≤ b ↔ Available g F b R) ∧ (x.2 ≤ b → Certain g F b R x.1) :=
  Route.two hg hz hr hl hq hx

theorem presets (ha : 1 < A) (hab : A ≤ B)
    (ht : 0 < c) (hu : c ≤ v) (hb : c*B ≤ 1) (hn : 0 < n) :
    (∃ P : Prices, P.card ≤ n ∧ Legal scale P ∧ Works scale 412 A B c v P) ↔
      B ≤ A*(v/c)^n :=
  exact_count ha hab ht hu hb hn

theorem measured (ha : 0 < α) (hn : ∀ x ∈ F, 0 ≤ x.1) :
    Robust F b α R x ↔ AllClimbs F b α R x :=
  robust_all ha.le hn

theorem preset_display (hv : 1.1 ≤ v) (hn : 0 < n) :
    (∃ P : Prices, P.card ≤ n ∧ Fixed.Offers v P) ↔ (5.4:ℝ) ≤ 5*(v/1.1)^n :=
  Fixed.exact_presets hv hn

theorem adaptive (h : Floor F 412 1 1 L) (hs : PricesUpTo F 1 q) (hi : 5 ≤ L ∧ L ≤ 5.4) :
    ((∃ y, Guarded F 412 1 1 1.1 y) →
      Accepts 412 1 (budget q 412 1 1 1.1 (5,5.4) 2)
        (choice q 412 1 (budget q 412 1 1 1.1 (5,5.4) 2))) ∧
    (Accepts 412 1 (budget q 412 1 1 1.1 (5,5.4) 2)
        (choice q 412 1 (budget q 412 1 1 1.1 (5,5.4) 2)) →
      Guarded F 412 1 1 1.11 (choice q 412 1 (budget q 412 1 1 1.1 (5,5.4) 2))) :=
  three_calls h hs hi

theorem paired (P : Adversary.Plan) (n : ℕ) :
    ∃ A F G, 5 ≤ A ∧ A ≤ 5.4 ∧ Adversary.Instance n A F ∧ Adversary.Instance n A G ∧
    Adversary.log P F n = Adversary.log P G n ∧
    ¬∃ x, Robust F 412 1 (1.1+0.08/9^n) x ∧ Robust G 412 1 (1.1+0.08/9^n) x :=
  Adversary.indistinguishable P n

end RouteClaim
