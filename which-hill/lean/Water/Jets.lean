import Water.Movie

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Movie
open Paired Paired.Sard

open Last SixCases LocalView Metric

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! The closeness may be required in all spatial derivatives up to
an arbitrarily chosen finite order, across the entire square. -/

abbrev embed := ContinuousLinearMap.inr ℝ ℝ Plane

theorem derivative_frame {G : Domain → ℝ} (hg : ContDiff ℝ ∞ G)
    (n : ℕ) (t : ℝ) (p : Plane) :
    iteratedFDeriv ℝ n (fun q => G (t,q)) p =
      (iteratedFDeriv ℝ n G (t,p)).compContinuousLinearMap fun _ => embed := by
  let F := fun w : Domain => G ((t,0)+w)
  have hh : ContDiff ℝ ∞ F := hg.comp (contDiff_const.add contDiff_id)
  have he : (fun q => G (t,q)) = F ∘ embed := by
    funext q
    simp [Function.comp,F,embed]
  rw [he,embed.iteratedFDeriv_comp_right hh _ (by exact_mod_cast le_top)]
  unfold F
  rw [iteratedFDeriv_comp_add_left]
  simp [embed]

theorem joint_derivatives {G : ℝ → Plane → ℝ}
    (hg : ContDiff ℝ ∞ (fun p : Domain => G p.1 p.2)) (n : ℕ) :
    Continuous (fun p : Domain => iteratedFDeriv ℝ n (G p.1) p.2) := by
  have hh := (ContinuousMultilinearMap.compContinuousLinearMapL (G := ℝ)
    (fun _ : Fin n => embed)).continuous.comp
      (hg.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top))
  exact hh.congr (fun p => (derivative_frame hg n p.1 p.2).symm)

theorem across_frame {Y : Type} [MetricSpace Y] {P : Domain → Y} (hp : Continuous P)
    (hd : 0 < d) :
    ∃ b > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) b, ∀ p ∈ frame, dist (P (t,p)) (P (0,p)) < d := by
  have hc := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod frame_compact).uniformContinuousOn_of_continuous hp.continuousOn
  obtain ⟨b,hb,hh⟩ := Metric.uniformContinuousOn_iff.mp hc d hd
  refine ⟨min 1 b,lt_min zero_lt_one hb,fun t ht p he => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht.2
  refine hh (t,p) ⟨⟨ht.1.le,h₁.le⟩,he⟩ (0,p) ⟨left_mem_Icc.mpr zero_le_one,he⟩ ?_
  rw [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ht.1,dist_self]
  exact max_lt h₂ hb

def near (k : ℕ) (d : ℝ) (f g : Plane → ℝ) : Prop :=
  ∀ p ∈ frame, |f p-g p| < d ∧
    ∀ n ≤ k, dist (iteratedFDeriv ℝ n f p) (iteratedFDeriv ℝ n g p) < d

theorem from_smooth {G : ℝ → Plane → ℝ}
    (hg : ContDiff ℝ ∞ (fun p : Domain => G p.1 p.2)) (k : ℕ) (hd : 0 < d) :
    ∃ b > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) b, near k d (G t) (G 0) := by
  induction k with
  | zero =>
    obtain ⟨b,hb,hh⟩ := across_frame hg.continuous hd
    obtain ⟨a,ha,he⟩ := across_frame (joint_derivatives hg 0) hd
    refine ⟨min b a,lt_min hb ha,fun t ht p hp => ⟨?_,fun n hn => ?_⟩⟩
    · exact (Real.dist_eq ..) ▸ hh t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩ p hp
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact he t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩ p hp
  | succ k ih =>
    obtain ⟨b,hb,hh⟩ := ih
    obtain ⟨a,ha,he⟩ := across_frame (joint_derivatives hg (k+1)) hd
    refine ⟨min b a,lt_min hb ha,fun t ht p hp => ?_⟩
    have hv := hh t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩ p hp
    refine ⟨hv.1,fun n hn => ?_⟩
    rcases Nat.eq_or_lt_of_le hn with rfl|hn
    · exact he t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩ p hp
    exact hv.2 _ (Nat.le_of_lt_succ hn)

end Water.Movie
