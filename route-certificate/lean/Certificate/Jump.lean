import Certificate.Perturb

noncomputable section
open Set Metric Filter Topology Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account Can)
open Water.Wrap Water.Spiral Water.Trade
namespace Route.Gate

variable {ε x y u s t a b c d : ℝ} {N : Ruler} {n : ℕ}

variable {R M α : ℝ} {m : ℕ}

theorem straight (N : Ruler) (n : ℕ) (hb : 412 ≤ b) :
    shortestR N (terrain n 0) b (2*N.diag) := by
  refine ⟨?_,fun _ h => direct_distance h⟩
  exact wait_until (direct N n (by norm_num : (0:ℝ) ∈ Icc 0 1)).1 le_rfl (by linarith)

theorem attainable (N : Ruler) (n : ℕ) (he : ε ∈ Icc (0:ℝ) 1) (hb : 400 ≤ b) :
    ∃ d, shortestR N (terrain n ε) b d := by
  obtain ⟨d,hd⟩ := through N n he
  exact attained (smooth_terrain n he).smooth.continuous (wait_until hd le_rfl hb)

theorem jump (N : Ruler) (hn : 0 < n) :
    ¬Regular N (terrain n 0) 412 := by
  intro reg
  obtain ⟨c,hc,hf⟩ := reg _ (straight N n le_rfl) 4.1 (by linarith [N.diag_range.2])
  have h := long hn (by norm_num : (0:ℝ) ∈ Icc 0 1) (by linarith : c < 412+0) hf
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem incompatible (N : Ruler) (hn : 0 < n) (hr : 0 ≤ R) (large : 4*R < 1.6*n+2.6)
    (he : ε ∈ Icc (0:ℝ) 1) (hb : b ∈ Ico (412:ℝ) (412+ε))
    (ha : 0 < α) (hd : Drift N (terrain n 0) (terrain n ε) (2*α)) :
    ¬CommonWalk N (terrain n 0) b R (2*α) := by
  rintro ⟨d,T,hT⟩
  have hf := smooth_terrain n (by norm_num : (0:ℝ) ∈ Icc 0 1)
  have hg := smooth_terrain n he
  have hq := (hT _ hg hd).1
  have hi : fitsR N (terrain n ε) d b :=
    ⟨T,T.bill.mp ((ascent hg T).mpr hq)⟩
  have hl := long hn he hb.2 hi
  obtain ⟨U,hu⟩ := (straight N n hb.1).1
  have h := (hT _ hf (drift_self N _ (by positivity))).2 _ U
    ((ascent hf U).mp (U.bill.mpr hu))
  linarith [mul_le_mul_of_nonneg_left N.diag_range.2 hr]

theorem no_certificate {f : Plane → ℝ} (hf : Admissible f) (hr : 0 ≤ R) (ha : 0 < α)
    (no : ¬CommonWalk N f b R (2*α)) (M : ℝ) :
    ¬SurveyWorks N f b M R α := by
  intro h
  obtain ⟨z,x,ht⟩ := readings_exist N hf b M R ha
  obtain ⟨T,_,hc⟩ := dispatch hf ha hr (h _ hf (drift_self N f (by positivity))) ht
  exact no ⟨_,T,hc⟩

/-- Choose one hill once the factor is specified. The *whole interval*
of hard budgets has length κ α, with κ independent of the survey error.
All the rulers share this hill, perturbation and interval. -/
theorem interval (R : ℝ) (hr : 1 < R) :
    ∃ n : ℕ, 0 < n ∧ Admissible (terrain n 0) ∧ bestPass (terrain n 0) = 400 ∧
      (∀ N, (∃ d, fitsR N (terrain n 0) d 400) ∧ ¬Regular N (terrain n 0) 412) ∧
      ∀ m : ℕ, ∃ κ ∈ Ioc (0:ℝ) 1, ∀ α ∈ Ioc (0:ℝ) 1,
        let g := terrain n (κ*α)
        Admissible g ∧ bestPass g = 400 ∧
        (∀ j ≤ m, ∀ p ∈ frame,
          ‖iteratedFDeriv ℝ j g p - iteratedFDeriv ℝ j (terrain n 0) p‖ ≤ α) ∧
        ∀ N : Ruler, Drift N (terrain n 0) g (2*α) ∧ (∃ d, fitsR N g d 400) ∧
          ∀ b ∈ Ico (412:ℝ) (412+κ*α),
            shortestR N (terrain n 0) b (2*N.diag) ∧
            (∃ e, shortestR N g b e ∧ R*(2*N.diag) < e) ∧
            ¬CommonWalk N (terrain n 0) b R (2*α) ∧
            ∀ M, ¬SurveyWorks N (terrain n 0) b M R α := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*R)
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have large : 4*R < 1.6*n+2.6 := by linarith
  have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
  have hf := smooth_terrain n h0
  refine ⟨n,hn',hf,terrain_pass n h0,fun N => ⟨through N n h0,jump N hn'⟩,?_⟩
  intro m
  obtain ⟨κ,hκ,h⟩ := calibration n m
  refine ⟨κ,hκ,?_⟩
  intro α ha
  obtain ⟨he,hd,hc⟩ := h α ha
  have he' := Ioc_subset_Icc_self he
  refine ⟨smooth_terrain n he',terrain_pass n he',hc,fun N => ⟨hd N,through N n he',?_⟩⟩
  intro b hb
  have hR : 0 ≤ R := by linarith
  have no := incompatible N hn' hR large he' hb ha.1 (hd N)
  refine ⟨straight N n hb.1,?_,no,no_certificate hf hR ha.1 no⟩
  obtain ⟨e,heq⟩ := attainable N n he' (by linarith [hb.1] : 400 ≤ b)
  exact ⟨e,heq,by linarith [long hn' he' hb.2 heq.1,mul_le_mul_of_nonneg_left N.diag_range.2 hR]⟩

end Route.Gate
