import Climb

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff ENNReal
open Water Water.Detour
namespace ClimbClaim

def charge (f : Plane → ℝ) {d : ℝ} (T : Trip frame P Q d) (b : ℝ) :=
  Within (fun t => f (T.go (d*((t+1)/2)))) b

def can (f : Plane → ℝ) (d b : ℝ) :=
  ∃ T : Trip frame P Q d, charge f T b

def least (f : Plane → ℝ) (b d : ℝ) :=
  can f d b ∧ ∀ e, can f e b → d ≤ e

def best (f : Plane → ℝ) (l d b : ℝ) :=
  can f d b ∧ ∀ e c, can f e c → d+l*b ≤ e+l*c

def wins (f : Plane → ℝ) (l : ℝ) {d : ℝ} (T : Trip frame P Q d) (b : ℝ) :=
  charge f T b ∧ best f l d b

def survey (f g : Plane → ℝ) :=
  Admissible f ∧ Admissible g ∧ bestPass f = 400 ∧ bestPass g = 400 ∧
  Measure.map f ground = Measure.map g ground ∧ Columns f g ∧
  Spiral.SameImages Wrap.box 800 1 (Wrap.profile3D f) (Wrap.profile3D g) ∧
  (∀ p, min (f p) 400 = min (g p) 400) ∧ (∀ a ≤ 400, dry f a = dry g a)

def same (f g : Plane → ℝ) :=
  ∀ l : ℝ, 0 < l → ∀ d : ℝ, ∀ T : Trip frame P Q d, ∀ b : ℝ,
    (wins f l T b ↔ wins g l T b) ∧
    (wins f l T b → ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))

def identical (f g : Plane → ℝ) :=
  survey f g ∧ same f g ∧ (∃ M, can f M 400 ∧ can g M 400)

abbrev A := Climb.hill false
abbrev B := Climb.hill true

open Climb.Map (Ruler Journey euclidean)

def chargeN (N : Ruler) (f : Plane → ℝ) {d : ℝ} (T : Journey N P Q d) (b : ℝ) :=
  Within (fun t => f (T.go (d*((t+1)/2)))) b

def canN (N : Ruler) (f : Plane → ℝ) (d b : ℝ) :=
  ∃ T : Journey N P Q d, Detours.Descent.Account (f ∘ T.go) 0 d b

def bestN (N : Ruler) (f : Plane → ℝ) (l d b : ℝ) :=
  canN N f d b ∧ ∀ e c, canN N f e c → d+l*b ≤ e+l*c

def leastN (N : Ruler) (f : Plane → ℝ) (b d : ℝ) :=
  canN N f d b ∧ ∀ e, canN N f e b → d ≤ e

def winsN (N : Ruler) (f : Plane → ℝ) (l : ℝ) {d : ℝ} (T : Journey N P Q d) (b : ℝ) :=
  chargeN N f T b ∧ bestN N f l d b

def sameN (N : Ruler) (f g : Plane → ℝ) :=
  ∀ l : ℝ, 0 < l → ∀ d : ℝ, ∀ T : Journey N P Q d, ∀ b : ℝ,
    (winsN N f l T b ↔ winsN N g l T b) ∧
    (winsN N f l T b → ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))

def allN (f g : Plane → ℝ) := identical f g ∧ ∀ N, sameN N f g

def fee (w l c : ℝ) := l * max (c-w) 0

def opt (N : Ruler) (f : Plane → ℝ) (φ : ℝ → ℝ) (d c : ℝ) :=
  canN N f d c ∧ ∀ e a, canN N f e a → d+φ c ≤ e+φ a

def matchFee (N : Ruler) (f g : Plane → ℝ) (φ : ℝ → ℝ) :=
  ∀ d : ℝ, ∀ T : Journey N P Q d, ∀ c : ℝ,
    ((chargeN N f T c ∧ opt N f φ d c) ↔ (chargeN N g T c ∧ opt N g φ d c)) ∧
    ((chargeN N f T c ∧ opt N f φ d c) → ∀ t ∈ Icc (0:ℝ) d, f (T.go t) = g (T.go t))

def readings (N : Ruler) (f : Plane → ℝ) (w : ℝ) : Set ℝ :=
  {r | ∃ l : ℝ, 0 < l ∧ ∃ e c, opt N f (fee w l) e c ∧ r = e+fee w l c}

def offers (N : Ruler) (f g : Plane → ℝ) (ε : ℝ) :=
  canN N f 8.2 412 ∧ (∀ d, canN N g d (412+ε) → 0.05/ε ≤ d) ∧
  canN N g (0.12/ε) 400 ∧ canN N g 4 (412+1.25*ε)

def examplePair (f g : Plane → ℝ) (ε : ℝ) :=
  allN f g ∧ (∀ p, |f p-g p| ≤ 2.5*ε) ∧
    ∀ N, offers N f g ε ∧
      ∀ φ : ℝ → ℝ, Continuous φ → Monotone φ →
        ((∀ a b : ℝ, a ≤ b → φ b - φ a ≤ (0.01/ε)*(b-a)) ∨ ConcaveOn ℝ (Ici 0) φ) →
        matchFee N f g φ

theorem counts (f : Plane → ℝ) (hf : Admissible f) (d b : ℝ) (T : Trip frame P Q d) :
    charge f T b ↔ ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = -1 → τ n = 1 →
    ∑ i ∈ Finset.range n, max (f (T.go (d*((τ (i+1)+1)/2))) -
      f (T.go (d*((τ i+1)/2)))) 0 ≤ b := Climb.same_bill T hf

theorem existence (f : Plane → ℝ) (hf : Admissible f) (l : ℝ) (hl : 0 < l) :
    ∃ d b, best f l d b := Detours.Price.exists_best hf hl

theorem common : survey A B :=
  ⟨Climb.admissible false,Climb.admissible true,Climb.pass false,Climb.pass true,
    Climb.law false,Climb.columns false,Climb.images false true,Climb.low_record false true,
    fun _ h => Climb.same_floors false true h⟩

theorem every_price : same A B := Climb.same_choices false true

theorem witnesses (i : Bool) :
    can (Climb.hill i) 4 415 ∧ can (Climb.hill i) 5 400 :=
  ⟨Climb.fast i,Climb.cheap i⟩

theorem first (b : ℝ) (hb : b ∈ Icc (411:ℝ) 414) :
    ∃ d, least A b d ∧ d ∈ Ioc (4.4:ℝ) 4.5 := Climb.caps_A hb

theorem second (b : ℝ) (hb : b ∈ Icc (411:ℝ) 414) :
    ∃ d, least B b d ∧ d ∈ Ioc (4.6:ℝ) 4.7 := Climb.caps_B hb

theorem margin (i j : Bool) (b d c l : ℝ) (hb : b ∈ Icc (411:ℝ) 414)
    (hs : least (Climb.hill i) b d) (hc : can (Climb.hill j) d c) (hl : 0 < l) :
    ∃ e a, can (Climb.hill j) e a ∧ e+l*a+1/15 ≤ d+l*c := Climb.missed hb hs j hc hl

theorem excluded (i j : Bool) (b d c l : ℝ) (hb : b ∈ Icc (411:ℝ) 414)
    (hs : least (Climb.hill i) b d) (hl : 0 < l) :
    ¬best (Climb.hill j) l d c := Climb.loses hb hs j hl c

theorem extra (f g : Plane → ℝ) (hg : Admissible g) (hp : bestPass g = 400)
    (h : ∀ l : ℝ, 0 < l → ∀ e c, best g l e c → ∀ v w, can f v w → e+l*c ≤ v+l*w)
    (d b ε : ℝ) (hf : can f d b) (he : 0 < ε) :
    ∃ e, least g (b+ε) e ∧ e ≤ d + (d-4) * (b-400) / ε := Climb.extra hg hp h hf he

theorem arbitrary (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ f g, identical f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∃ d e, least f 412 d ∧ least g 412 e ∧ d ≤ 8.2 ∧ K*d < e :=
  Climb.Ring.unbounded hK hδ

theorem whole_interval (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ f g, identical f g ∧ (∀ p, |f p-g p| ≤ 2.5*ε) ∧
      ∀ b ∈ Icc 412 (412+ε), ∃ d e, least f b d ∧ least g b e ∧
        d ≤ 8.2 ∧ 0.05/ε ≤ e := Climb.Ring.robust hε

theorem limit (f g : Plane → ℝ) (h : identical f g) (d : ℝ)
    (hf : can f d 412) (hd : d ≤ 8.2) (ε : ℝ) (he : 0 < ε) :
    ∃ e, least g (412+ε) e ∧ e ≤ 8.2+50.4/ε := Climb.Ring.sharp_upper h hf hd he

theorem partitions (N : Ruler) (f : Plane → ℝ) (d b : ℝ) (T : Journey N P Q d) :
    chargeN N f T b ↔ Detours.Descent.Account (f ∘ T.go) 0 d b := T.bill

theorem ascent (N : Ruler) (f : Plane → ℝ) (hf : Admissible f) (d b : ℝ) (T : Journey N P Q d) :
    chargeN N f T b ↔ ∀ (n : ℕ) (τ : ℕ → ℝ), Monotone τ → τ 0 = -1 → τ n = 1 →
    ∑ i ∈ Finset.range n, max (f (T.go (d*((τ (i+1)+1)/2))) -
      f (T.go (d*((τ i+1)/2)))) 0 ≤ b := Climb.Map.ascent hf T

theorem optimumN (N : Ruler) (f : Plane → ℝ) (hf : Admissible f) (l : ℝ) (hl : 0 < l) :
    ∃ d b, bestN N f l d b := Climb.Map.optimum N hf hl

theorem straight (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ f g, identical f g ∧ sameN euclidean f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∃ d e, leastN euclidean f 412 d ∧ leastN euclidean g 412 e ∧ d ≤ 8.2 ∧ K*d < e :=
  Climb.Map.plain hK hδ

theorem simultaneous (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ f g, allN f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∀ N, ∃ d e, leastN N f 412 d ∧ leastN N g 412 e ∧ d ≤ 8.2 ∧ K*d < e :=
  Climb.Map.unbounded hK hδ

theorem intervalN (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ f g, allN f g ∧ (∀ p, |f p-g p| ≤ 2.5*ε) ∧
      ∀ N, ∀ b ∈ Icc 412 (412+ε), ∃ d e, leastN N f b d ∧ leastN N g b e ∧
        d ≤ 8.2 ∧ 0.05/ε ≤ e := Climb.Map.together hε

theorem upperN (N : Ruler) (f g : Plane → ℝ) (hg : Admissible g) (hp : bestPass g = 400)
    (hs : sameN N f g) (d : ℝ) (hf : canN N f d 412) (hd : d ≤ 8.2) (ε : ℝ) (he : 0 < ε) :
    ∃ e, leastN N g (412+ε) e ∧ e ≤ 8.2+(8.2-2*N.norm 1 1)*12/ε :=
  Climb.Map.flexible hg hp hs hf hd he

theorem tradeoff (F : ℝ → ℝ → Prop) (L A d b ε : ℝ) (h₀ : L ≤ d)
    (lower : ∀ e c, F e c → L ≤ e ∧ A ≤ c)
    (raise : ∀ e c c', F e c → c ≤ c' → F e c')
    (attain : ∀ e c, F e c → ∃ a, F a c ∧ ∀ v, F v c → a ≤ v)
    (test : ∀ l : ℝ, 0 < l → ∃ e c, F e c ∧ e+l*c ≤ d+l*b) (he : 0 < ε) :
    ∃ a, (F a (b+ε) ∧ ∀ v, F v (b+ε) → a ≤ v) ∧ a ≤ d + (d-L)*(b-A)/ε :=
  Climb.Map.compare h₀ lower raise attain test he

theorem fee_optimum (N : Ruler) (f : Plane → ℝ) (hf : Admissible f)
    (φ : ℝ → ℝ) (hc : Continuous φ) (hm : Monotone φ) :
    ∃ d c, opt N f φ d c := Climb.Map.offer N hf hc hm

theorem read_cap (N : Ruler) (f : Plane → ℝ) (hf : Admissible f) (w d : ℝ) :
    IsLUB (readings N f w) d ↔ leastN N f w d := Climb.Map.reads_distance hf

theorem finite (N : Ruler) (f : Plane → ℝ) (hf : Admissible f) (w : ℝ) :
    BddAbove (readings N f w) ↔ ∃ d, canN N f d w := Climb.Map.reads_feasibility hf

theorem ceiling (K δ R : ℝ) (hK : 0 < K) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ f g, allN f g ∧ (∀ p, |f p-g p| < δ) ∧
      ∀ N, (∀ w : ℝ, ∀ l ∈ Icc (0:ℝ) R, matchFee N f g (fee w l)) ∧
        (∀ φ : ℝ → ℝ, Continuous φ → Monotone φ → ConcaveOn ℝ (Ici 0) φ → matchFee N f g φ) ∧
        ∃ d e, leastN N f 412 d ∧ leastN N g 412 e ∧ d ≤ 8.2 ∧ K*d < e :=
  Climb.Map.bounded_rates hK hδ hR

theorem family (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    ∃ f g, examplePair f g ε := Climb.Map.construct hε

theorem hidden (ε : ℝ) (f g : Plane → ℝ) (h : examplePair f g ε)
    (N : Ruler) (w l : ℝ) (hl : l ∈ Icc (0:ℝ) (0.01/ε)) :
    matchFee N f g (fee w l) := Climb.Map.witness.waivers h N w hl

theorem visible (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 0.001)
    (N : Ruler) (f g : Plane → ℝ) (h : offers N f g ε) (l a b d c : ℝ) (hl : 6.2/ε ≤ l)
    (ha : opt N f (fee 412 l) a b) (hb : opt N g (fee 412 l) d c) :
    a+fee 412 l b ≤ 8.2 ∧ 8.2 < d+fee 412 l c := Climb.Map.separate hε h hl ha hb

theorem overspend (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 0.001)
    (N : Ruler) (f g : Plane → ℝ) (h : offers N f g ε) (l d c : ℝ)
    (hl : l ∈ Icc (0:ℝ) (0.03/ε^2)) (hb : opt N g (fee 412 l) d c) :
    d+fee 412 l c < 0.05/ε ∧ ¬canN N g d (412+ε) ∧ 412+ε < c :=
  Climb.Map.too_cheap hε h hl hb

theorem keep_within (ε : ℝ) (hε : 0 < ε)
    (N : Ruler) (f g : Plane → ℝ) (h : offers N f g ε) (l d c : ℝ)
    (hl : 0.12/ε^2 ≤ l) (hb : opt N g (fee 412 l) d c) :
    c ≤ 412+ε ∧ 0.05/ε ≤ d ∧ d+fee 412 l c ≤ 0.12/ε :=
  Climb.Map.enough hε h hl hb

theorem between (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 0.001) :
    6.2/ε < 0.03/ε^2 := Climb.Map.between_rates hε

theorem fixed_shape :
    ∃ H : Plane → ℝ, ContDiff ℝ ∞ H ∧ ∀ ε ∈ Ioc (0:ℝ) 0.001,
      ∃ f g, examplePair f g ε ∧ f - g = ε • H := Climb.Map.one_shape

theorem jets (m : ℕ) (K δ R : ℝ) (hK : 0 < K) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ ε ∈ Ioc (0:ℝ) 0.001, ∃ f g, examplePair f g ε ∧ R ≤ 0.01/ε ∧
      (∀ p, |f p-g p| < δ) ∧
      (∀ j ≤ m, ∀ p ∈ frame, ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j g p‖ < δ) ∧
      ∀ N, ∃ d e, leastN N f 412 d ∧ leastN N g 412 e ∧ d ≤ 8.2 ∧ K*d < e :=
  Climb.Map.close_through m hK hδ hR

end ClimbClaim
