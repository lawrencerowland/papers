import Certificate.Coil

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}


def profile (ε t : ℝ) :=
  388-ε+(top 1 t-(388-ε))*Real.smoothTransition t

theorem profile_inc (he : ε ∈ Icc (0:ℝ) 1) :
    MonotoneOn (profile ε) (Icc (0:ℝ) 1) := by
  intro s hs t ht h
  unfold profile
  apply add_le_add_left
  apply mul_le_mul _ (smoothTransition.monotone h) (smoothTransition.nonneg _)
  · linarith [(high (show t ∈ strip from ⟨by linarith [ht.1],by linarith [ht.2]⟩) okP).1,he.1]
  unfold top
  nlinarith [ht.2]

theorem diag_up (n : ℕ) (ε : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    terrain n ε (t,t) = profile ε t := by
  rw [terrain,Function.comp_apply,fixed_diagonal _ ht.2,base,
    edge_one (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩ : |t| ≤ 1.6),one_mul,
    north _ _ ht,sill_flat _ (by linarith [ht.2,neg_le_abs (t-1.5)] : 0.05 ≤ |t-1.5|)]
  rfl

theorem diag_down (n : ℕ) (ε : ℝ) (ht : t ∈ Icc (-1:ℝ) 0) :
    terrain n ε (t,t) = profile ε (-t) := by
  rw [terrain,Function.comp_apply,fixed_diagonal _ (by linarith [ht.2] : t ≤ 1),base,
    edge_one (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩ : |t| ≤ 1.6),one_mul,
    south _ _ ht,sill_flat _ (by linarith [ht.2,neg_le_abs (t-1.5)] : 0.05 ≤ |t-1.5|)]
  unfold profile top
  ring

theorem first_half (N : Ruler) (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) :
    legible N (terrain n ε) P (0,0) N.diag (412+ε) := by
  let γ := fun t : ℝ => (t-1,t-1)
  have key (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      terrain n ε (γ s) = profile ε (1-s) := by
    unfold γ
    rw [diag_down _ _ (show s-1 ∈ Icc (-1:ℝ) 0 from
      ⟨by linarith [hs.1],by linarith [hs.2]⟩),neg_sub]
  have h := segment (N:=N) (γ:=γ) (f:=terrain n ε) (b:=412+ε)
    (by linarith [N.diag_range.1] : 0 < N.diag)
    (by
      intro t ht
      have hu : t-1 ∈ strip := ⟨by linarith [ht.1],by linarith [ht.2]⟩
      exact on_frame hu hu)
    (by
      intro s t
      change N.norm (s-1-(t-1)) (s-1-(t-1)) ≤ _
      rw [sub_sub_sub_cancel_right,N.along,mul_comm])
    (by
      refine ⟨fun t => -terrain n ε (γ t),?_,?_⟩
      · change -terrain n ε (γ 1) - -terrain n ε (γ 0) ≤ _
        rw [key _ (by norm_num : (0:ℝ) ∈ Icc 0 1),key _ (by norm_num : (1:ℝ) ∈ Icc 0 1)]
        norm_num [profile,top,smoothTransition.one_of_one_le,smoothTransition.zero_of_nonpos]
        linarith
      intro s t hs hst ht
      simp only [Function.comp_apply, key s ⟨hs,hst.trans ht⟩,key t ⟨hs.trans hst,ht⟩]
      constructor
      · exact neg_le_neg (profile_inc he ⟨by linarith,by linarith⟩
          ⟨by linarith,by linarith⟩ (by linarith))
      linarith)
  simpa only [γ,P,zero_sub,sub_self] using h

theorem last_half (N : Ruler) (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) :
    legible N (terrain n ε) (0,0) Q N.diag 0 := by
  apply segment (N:=N) (γ:=fun t => (t,t)) (d:=N.diag)
    (by linarith [N.diag_range.1])
  · intro t ht
    have hu : t ∈ strip := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact on_frame hu hu
  · intro s t
    change N.norm (s-t) (s-t) ≤ _
    rw [N.along,mul_comm]
  refine ⟨fun _ => 0,by norm_num,?_⟩
  intro s t hs hst ht
  have ha : s ∈ Icc (0:ℝ) 1 := ⟨hs,hst.trans ht⟩
  have hb : t ∈ Icc (0:ℝ) 1 := ⟨hs.trans hst,ht⟩
  rw [Function.comp_apply,Function.comp_apply,diag_up n ε ha,diag_up n ε hb,sub_zero]
  exact ⟨le_rfl,sub_nonpos.mpr (profile_inc he ha hb hst)⟩

theorem direct (N : Ruler) (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) :
    shortestR N (terrain n ε) (412+ε) (2*N.diag) := by
  exact ⟨by simpa only [two_mul,add_zero] using
    ((first_half N n he).join (last_half N n he)),fun _ h => direct_distance h⟩

end Route.Gate
