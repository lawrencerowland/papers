import FiniteFactor
import Telescope
open Function Set
open scoped BigOperators
noncomputable section
namespace FiniteSums
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r n k h L M : ℕ}
variable {A B D C : Set ℕ} {a b c u v ε δ : ℝ}
open scoped Classical
open Filter MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {T : X → X} {f g : X → ℝ}
variable {G : Set (Set ℕ)} {α : Type*} [Fintype α]

theorem retained (P : ι → Prop) (W V : ι → ℝ)
    (p : ∀ i, P i → b ≤ V i) :
    b * mean (fun i => bit (P i)) - mean (fun i => |W i - V i|) ≤
    mean (fun i => bit (P i) * W i) := by
  rw [←mean_mul,←mean_sub]
  apply mean_mono
  intro i
  by_cases h : P i
  · rw [yes h,one_mul,mul_one]
    linarith only [neg_le_abs (W i - V i),p i h]
  rw [no h,zero_mul,mul_zero]
  exact sub_nonpos.mpr (abs_nonneg _)

/- For each box of old directions, use a single new interval of
   the same length. The selected start is shared by the whole box. -/
theorem expand_box [NeZero L] (s : MeasurePreserving T μ μ) (w : Word A T f)
    (P : Vec r → Prop) (y : Vec r) (u : ∀ v, P v → fs A v)
    (p : δ < mean (fun i : Sample r L => bit (P (shift y i)) *
      corr μ T (fun _ => f) (shift y i))) :
    ∃ b, δ ≤ fraction (fs A) (put b y) L := by
  obtain ⟨b,t⟩ := common_interval (L:=L) s w (fun i : Sample r L => P (shift y i))
    (fun i => total (shift y i)) p
  refine ⟨b,t.trans ?_⟩
  unfold fraction
  rw [mean_cons (r:=r) (fun x : Sample (r+1) L => bit (fs A (shift (put b y) x)))]
  apply mean_mono
  intro i
  apply mean_mono
  intro j
  rw [shift_cons,fs_more]
  exact bit_mono fun a => ⟨u _ a.1,a.2⟩

theorem expand (s : MeasurePreserving T μ μ) (w : Word A T f)
    (P : Vec r → Prop) (u : ∀ v, P v → fs A v) (p : large P)
    (d : 0 < b) (l : ∀ v, P v → b ≤ corr μ T (fun _ => g) v)
    (e : ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ y : Vec r,
      distance μ T (fun _ => f) (fun _ => g) y L ≤ ε) :
    systems A (r+1) := by
  obtain ⟨δ,z,freqs⟩ := p
  have t : 0 < b*δ/4 := by positivity
  obtain ⟨m,h⟩ := eventually_atTop.mp (e _ t)
  refine ⟨_,t,fun M => ?_⟩
  obtain ⟨L,k,y,q⟩ := freqs (max M m)
  letI : NeZero L := ⟨by omega⟩
  refine ⟨L,by omega,?_⟩
  suffices a0 : b*δ/4 < mean (fun i : Sample r L => bit (P (shift y i)) *
      corr μ T (fun _ => f) (shift y i)) by
    obtain ⟨b',z'⟩ := expand_box s w P y u a0
    exact ⟨put b' y,z'⟩
  let W := fun (g : X → ℝ) (i : Sample r L) => corr μ T (fun _ => g) (shift y i)
  apply lt_of_lt_of_le _ (retained (fun i => P (shift y i)) (W f) (W g)
    (fun i => l _))
  change b*δ/4 < b*fraction P y L - distance μ T (fun _ => f) (fun _ => g) y L
  linarith only [mul_le_mul_of_nonneg_left q d.le,h L (by omega) y,t]

theorem grow (p : stages G μ T g) (s : MeasurePreserving T μ μ)
    (w : Word A T f) (u : posObs g) (d : 0 < ∫ x, g x ∂μ)
    (a : HK μ T) (z : a.u r (fun x => f x - g x) = 0)
    (q : ∀ D ∈ G, systems (A ∩ D) r) :
    systems A (r+1) := by
  obtain ⟨D,t,b,h,l⟩ := p.cube s u d r
  have w0 : posObs f := by
    refine ⟨w.nice,fun x => ?_⟩
    rcases w.letter x with x0 | x1
    · exact x0.ge
    exact zero_le_one.trans_eq x1.symm
  apply expand s w (fs (A ∩ D)) _ (q D t) h _ (fun _ ε =>
    a.replace_all s w.nice u.1 (unit_difference w0 u) z ε)
  · exact fun _ v e j => (v e j).1
  exact fun v y => l v (fun e j => (y e j).2)

end FiniteSums

#print axioms FiniteSums.retained
#print axioms FiniteSums.expand_box
#print axioms FiniteSums.expand
#print axioms FiniteSums.grow
