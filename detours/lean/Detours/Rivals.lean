import Detours.Rounds

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Detours
open Paired Paired.Sard Water Water.Detour


open Real Ridge
namespace Waves

variable {N M : Plan} {R : ℝ → ℝ} {ε : ℝ}

/-- Arbitrarily close to zero, one trip can exceed the other
by any prescribed factor. -/
def wins (f g : Plane → ℝ) :=
  ∀ C : ℝ, ∀ a > (0:ℝ), ∃ δ ∈ Ioo 0 a, C * L g δ < L f δ

theorem wins_of (hM : Good M) (h : ∀ i, longer_at i (mountain N) (mountain M)) :
    wins (mountain N) (mountain M) := by
  intro C a ha
  obtain ⟨i,hi⟩ := exists_nat_gt (max C (1/a))
  obtain ⟨δ,hd,hg⟩ := h i
  obtain ⟨hc,hb⟩ := max_lt_iff.mp hi
  have hs : 1/((i:ℝ)+1) < a := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ ha).mp (by linarith)
  have he := (attained hM.fixed.1 hd.1).1.some.nonneg
  exact ⟨δ,⟨hd.1,hd.2.trans hs⟩,(mul_le_mul hc.le
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) he (Nat.cast_nonneg i)).trans_lt hg⟩

theorem two_plans (hN : Good N) (k : ℕ) :
    ∃ U V : Plan, Good U ∧ Good V ∧ Extend k 0 N U ∧ Extend k 0 N V ∧
      wins (mountain U) (mountain V) ∧ wins (mountain V) (mountain U) := by
  obtain ⟨F,hF,hs⟩ := follow ⟨N,N,hN,hN,k⟩
  have hk : StrictMono (fun i => (F i).stop) := strictMono_nat_of_lt_succ fun i => (hs i).1
  obtain ⟨U,hu,hU⟩ := settle (fun i => (F i).a) _ hk (fun i => (F i).ha)
    (fun i => (hs i).2.1)
  obtain ⟨V,hv,hV⟩ := settle (fun i => (F i).b) _ hk (fun i => (F i).hb)
    (fun i => (hs i).2.2.1)
  refine ⟨U,V,hu,hv,by simpa only [hF] using hU 0,by simpa only [hF] using hV 0,
    wins_of hv ?_,wins_of hu ?_⟩
  · intro i
    exact (hs i).2.2.2.1 U V hu hv (hU (i+1)).same (hV (i+1)).same
  intro i
  exact (hs i).2.2.2.2 V U hv hu (hV (i+1)).same (hU (i+1)).same

def above (f : Plane → ℝ) (R : ℝ → ℝ) :=
  ∀ C : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, C * (1+|R δ|) < L f δ

/-- The same record can conceal two detours with no eventual ranking.
Both can beat any one subpower target, and agree on any prescribed finite
set of columns and at every water level outside the specified band. -/
theorem leapfrog (R : ℝ → ℝ) (hR : Subpower R) (ε : ℝ) (he : 0 < ε)
    (X : Set ℝ) (hx : X.Finite) :
    ∃ f g : Plane → ℝ,
      Last.alternatives f 1 ∧ Last.alternatives g 1 ∧
      Last.same f (Last.hill 0) ∧ Last.same g (Last.hill 0) ∧ Last.same f g ∧
      (∀ x ∈ X, ∀ y, f (x,y) = g (x,y)) ∧
      (∀ p, |f p-g p| < ε) ∧
      (∀ a, ε ≤ |a-400| → Water.Detour.dry f a = Water.Detour.dry g a) ∧
      (∀ δ ≥ ε, L f δ = L g δ) ∧
      above f R ∧ above g R ∧ wins f g ∧ wins g f := by
  obtain ⟨b,hb⟩ := (hx.image (fun x => cell (4*x))).bddAbove
  obtain ⟨k,hk⟩ := local_prefix he
  obtain ⟨U,V,hu,hv,hU,hV,hs,ht⟩ := two_plans (scheduled hR) (max k (b+1))
  have ha := hU.same.symm.trans hV.same
  have hh := hk (ha.mono (le_max_left _ _))
  refine ⟨mountain U,mountain V,hu.fixed,hv.fixed,reference (built hu.slow),reference (built hv.slow),
    hu.record hv,?_,hh.close he,fun _ h => hh.water he h,
    fun _ h => hh.length hu.fixed.2.2.1 hv.fixed.2.2.1 he h,
    faster hu hR (Eventually.of_forall hU.more),faster hv hR (Eventually.of_forall hV.more),hs,ht⟩
  intro x h y
  have hu' : cell (4*x) ≤ b := hb ⟨x,h,rfl⟩
  exact depend (ha _ (by omega)) y

theorem feasible_rate : Subpower (fun _ => 1) := fun p hp => by
  simpa only [mul_one] using vanish hp

end Waves
end Detours
