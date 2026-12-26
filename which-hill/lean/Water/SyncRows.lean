import Water.FirstStop

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.Track
open Paired Paired.Sard Last SixCases LocalView Movie Compass

local notation "S" => Real.smoothTransition
variable {u v x y z a b c d r t k L : ℝ}


/-! Make a finite list of fast waves nearly restart at once, while
prescribing the limiting phase of the slow waves. We use pairs of
indices, letting the second go to infinity first. -/

abbrev later : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem square_far {α : Type} {l : Filter α} {f : α → ℝ} (h : Tendsto f l atTop) :
    Tendsto (fun n => (f n)^2) l atTop := by
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
  nlinarith

theorem slow_phase {f : ℕ → ℝ} (h : Tendsto f atTop atTop)
    (hs : ∀ n, ∃ m : ℕ, f n = a+m*(2*π)) (c : ℝ) :
    Tendsto (fun n => sin (√((f n)^2 + c))) atTop (𝓝 (sin a)) := by
  have hh := (square_far h).atTop_add (tendsto_const_nhds (x := c))
  have hd : Tendsto (fun n => √((f n)^2+c)+f n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (sqrt_nonneg _)) h
  have he : Tendsto (fun n => √((f n)^2+c)-f n) atTop (𝓝 0) := by
    refine (hd.const_div_atTop c).congr' ?_
    filter_upwards [hh.eventually (eventually_ge_atTop 0),hd.eventually (eventually_gt_atTop 0)]
      with n hn hm
    exact (div_eq_iff hm.ne').mpr (by nlinarith [sq_sqrt hn])
  have hh' := continuous_sin.continuousAt.tendsto.comp (he.add_const a)
  rw [zero_add] at hh'
  refine hh'.congr' (Eventually.of_forall fun n => ?_)
  change sin (√((f n)^2+c)-f n+a) = _
  obtain ⟨m,hm⟩ := hs n
  let z := √((f n)^2+c)-f n+a
  refine (sin_add_nat_mul_two_pi z m).symm.trans ?_
  congr 1
  unfold z
  linarith


variable {U : Set ℝ} {f : ℕ → ℝ}

def settled (f : ℕ → ℝ) (u : ℝ) : Prop :=
  ∃ p q : ℝ, Tendsto (fun n => sin ((f n)^2*u)) atTop (𝓝 p) ∧
    Tendsto (fun n => cos ((f n)^2*u)) atTop (𝓝 q)

theorem select_phases (hf : U.Finite) (a : ℝ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧ (∀ n, ∃ m : ℕ, f n = a+m*(2*π)) ∧
      ∀ u ∈ U, settled f u := by
  letI : Fintype U := hf.fintype
  let g (n : ℕ) := a+n*(2*π)
  let X (n : ℕ) (u : U) := (sin ((g n)^2*u.val),cos ((g n)^2*u.val))
  let I : Set ℝ := Icc (-1) 1
  have hc : IsCompact {x : U → ℝ × ℝ | ∀ u, x u ∈ I ×ˢ I} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc.prod isCompact_Icc)
  obtain ⟨p,_,φ,hφ,hp⟩ := hc.tendsto_subseq (x := X)
    (fun _ _ => ⟨⟨neg_one_le_sin _,sin_le_one _⟩,⟨neg_one_le_cos _,cos_le_one _⟩⟩)
  have hg : Tendsto g atTop atTop := tendsto_const_nhds.add_atTop
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0:ℝ)<2*π))
  refine ⟨g ∘ φ,hg.comp hφ.tendsto_atTop,fun n => ⟨φ n,rfl⟩,fun u hu => ?_⟩
  have h := tendsto_pi_nhds.mp hp ⟨u,hu⟩
  exact ⟨_,_,h.fst_nhds,h.snd_nhds⟩

theorem quick_phase (h : settled f u) (d : ℝ) :
    Tendsto (fun n : ℕ × ℕ => sin (((f n.2)^2 + (d-(f n.1)^2))*u))
      later (𝓝 (sin (d*u))) := by
  obtain ⟨p,q,hp,hq⟩ := h
  have h₁ : Tendsto Prod.fst later atTop := tendsto_fst.mono_left curry_le_prod
  have h₂ : Tendsto Prod.snd later atTop := tendsto_snd.mono_left curry_le_prod
  have hh : p^2+q^2=1 := tendsto_nhds_unique_of_eventuallyEq
    ((hp.pow 2).add (hq.pow 2)) tendsto_const_nhds
    (Eventually.of_forall fun _ => sin_sq_add_cos_sq _)
  have hc := ((hp.comp h₂).mul (hq.comp h₁)).sub ((hq.comp h₂).mul (hp.comp h₁))
  have he := ((hq.comp h₂).mul (hq.comp h₁)).add ((hp.comp h₂).mul (hp.comp h₁))
  have hs := (hc.mul_const (cos (d*u))).add (he.mul_const (sin (d*u)))
  rw [show (p*q-q*p)*cos (d*u)+(q*q+p*p)*sin (d*u)=sin (d*u) by
    rw [show p*q-q*p=0 by ring,show q*q+p*p=1 by linarith];ring] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [show ((f n.2)^2+(d-(f n.1)^2))*u = (f n.2)^2*u - (f n.1)^2*u + d*u by ring,
    sin_add,sin_sub,cos_sub]


theorem sync (hf : U.Finite) (a d : ℝ) :
    ∃ K : ℕ × ℕ → ℝ, Tendsto K later atTop ∧
      Tendsto (fun n => sin (√(K n))) later (𝓝 (sin a)) ∧
      ∀ u ∈ U, Tendsto (fun n => sin (K n*u)) later (𝓝 (sin (d*u))) := by
  obtain ⟨f,hf',hs,ha⟩ := select_phases hf a
  refine ⟨fun n => (f n.2)^2+(d-(f n.1)^2),?_,?_,fun u hu => quick_phase (ha u hu) d⟩
  · refine tendsto_def.mpr fun V hv => mem_curry_iff.mpr (Eventually.of_forall fun n => ?_)
    have he := (square_far hf').atTop_add (tendsto_const_nhds (x := d-(f n)^2))
    exact he hv
  refine tendsto_def.mpr fun V hv => mem_curry_iff.mpr (Eventually.of_forall fun n => ?_)
  exact slow_phase hf' hs (d-(f n)^2) hv

end Water.Track
