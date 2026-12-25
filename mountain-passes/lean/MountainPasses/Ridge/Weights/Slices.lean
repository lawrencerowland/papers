import MountainPasses.Ridge.Model.Grouping

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {w : ℝ → ℝ}

variable {t : ℝ} {a : ℂ}

variable {u : Fin (n+1)}

variable {G : ℂ → ℝ} {A : Set ℂ} {p q : ℂ → ℝ} {d e : ℝ → ℝ}

/-- A slice identity for all nonnegative Borel tests. The upper limit
keeps the formula valid right up to a quadratic peak. -/
def Slices (G : ℂ → ℝ) (A : Set ℂ) (p : ℂ → ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ z in A, ENNReal.ofReal (p z) * g (G z)) =
    ∫⁻ s in Iic (1:ℝ), ENNReal.ofReal (d s) * g s

/-- A nonnegative plane weight with smooth height densities on every
leaf strip. This is additive, with no division by a chart Jacobian. -/
structure Sample (G : ℂ → ℝ) (n : ℕ) where
  wt : ℂ → ℝ
  den : Fin (n+1) → ℝ → ℝ
  smooth : ContDiff ℝ ∞ wt
  nonneg : ∀ z, 0 ≤ wt z
  den_sm : ∀ i, ContDiff ℝ ∞ (den i)
  den_nn : ∀ i s, 0 ≤ den i s
  gives : ∀ i, Slices G (lane i) wt (den i)

namespace Slices

theorem zero (G : ℂ → ℝ) (A : Set ℂ) : Slices G A (fun _ => 0) (fun _ => 0) := by
  intro g _
  simp

theorem add (h : Slices G A p d) (k : Slices G A q e)
    (hG : Measurable G) (hp : Measurable p) (hd : Measurable d)
    (hp' : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hd' : ∀ s, 0 ≤ d s) (he : ∀ s, 0 ≤ e s) :
    Slices G A (fun z => p z+q z) (fun s => d s+e s) := by
  intro g hg
  simp only [ENNReal.ofReal_add (hp' _) (hq _),ENNReal.ofReal_add (hd' _) (he _),add_mul]
  rw [lintegral_add_left (f := fun z => ENNReal.ofReal (p z) * g (G z)) (hp.ennreal_ofReal.mul (hg.comp hG)),
    lintegral_add_left (hd.ennreal_ofReal.mul hg),h g hg,k g hg]

theorem sum {α : Type} (s : Finset α) {P : α → ℂ → ℝ} {D : α → ℝ → ℝ}
    (hG : Measurable G) (hp : ∀ i ∈ s, Measurable (P i)) (hd : ∀ i ∈ s, Measurable (D i))
    (hp' : ∀ i ∈ s, ∀ z, 0 ≤ P i z) (hd' : ∀ i ∈ s, ∀ t, 0 ≤ D i t)
    (h : ∀ i ∈ s, Slices G A (P i) (D i)) :
    Slices G A (fun z => ∑ i ∈ s, P i z) (fun t => ∑ i ∈ s, D i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero G A
  | @insert i s hi ih =>
    have hsub := Finset.subset_insert i s
    have ht := Finset.mem_insert_self i s
    simp only [Finset.sum_insert hi]
    exact (h i ht).add (ih (fun k hk => hp k (hsub hk)) (fun k hk => hd k (hsub hk))
      (fun k hk => hp' k (hsub hk)) (fun k hk => hd' k (hsub hk))
      (fun k hk => h k (hsub hk))) hG (hp i ht) (hd i ht) (hp' i ht)
      (fun _ => Finset.sum_nonneg (fun k hk => hp' k (hsub hk) _)) (hd' i ht)
      (fun _ => Finset.sum_nonneg (fun k hk => hd' k (hsub hk) _))

theorem weight (h : Slices G A p d) {k : ℝ → ℝ} (hk : Measurable k)
    (hp : ∀ z, 0 ≤ p z) (hd : ∀ t, 0 ≤ d t) :
    Slices G A (fun z => p z*k (G z)) (fun t => d t*k t) := by
  intro g hg
  simp only [ENNReal.ofReal_mul (hp _),ENNReal.ofReal_mul (hd _),mul_assoc]
  exact h _ (hk.ennreal_ofReal.mul hg)

theorem congr (h : Slices G A p d) (hA : MeasurableSet A) (hp : EqOn q p A) (hd : EqOn e d (Iic 1)) :
    Slices G A q e := by
  intro g hg
  have he : ∀ᵐ z ∂volume.restrict A, q z = p z := by
    exact (ae_restrict_mem hA).mono (fun _ hz => hp hz)
  exact (lintegral_congr_ae (he.mono fun z hz => by rw [hz])).trans
    ((h g hg).trans (setLIntegral_congr_fun measurableSet_Iic fun s hs => by rw [hd hs]))

end Slices

namespace Sample

def sum {α : Type} (hG : Continuous G) (s : Finset α) (k : α → Sample G n) :
    Sample G n where
  wt z := ∑ a ∈ s, (k a).wt z
  den i t := ∑ a ∈ s, (k a).den i t
  smooth := ContDiff.sum fun a _ => (k a).smooth
  nonneg _ := Finset.sum_nonneg fun a _ => (k a).nonneg _
  den_sm _ := ContDiff.sum fun a _ => (k a).den_sm _
  den_nn _ _ := Finset.sum_nonneg fun a _ => (k a).den_nn _ _
  gives i := Slices.sum s hG.measurable
    (fun a _ => (k a).smooth.continuous.measurable)
    (fun a _ => ((k a).den_sm i).continuous.measurable)
    (fun a _ => (k a).nonneg) (fun a _ => (k a).den_nn i) (fun a _ => (k a).gives i)

/-- A correction carried strictly inside one strip, hence zero near all
the saddles. -/
def ForLeaf (p : Sample G n) (i : Fin (n+1)) : Prop :=
  ∀ z ∉ lane i, p.wt =ᶠ[𝓝 z] fun _ => 0

theorem ForLeaf.sum {α : Type} (hG : Continuous G) (s : Finset α) {k : α → Sample G n}
    (h : ∀ a ∈ s, (k a).ForLeaf i) : (Sample.sum hG s k).ForLeaf i := by
  intro z hz
  have he : ∀ᶠ u in 𝓝 z, ∀ a ∈ s, (k a).wt u = 0 :=
    (eventually_all_finite s.finite_toSet).mpr fun a ha => h a ha z hz
  filter_upwards [he] with u hu
  exact Finset.sum_eq_zero hu

end Sample

end MountainPasses.Ridge
