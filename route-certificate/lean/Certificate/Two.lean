import Certificate.Basic

noncomputable section
namespace Route

variable {g p : Fee} {F : Menu} {x y : Pair} {b L R m n t u : ℝ}

theorem score_le (hx : Wins F (test g m) x) (hq : Quote F (test g 0) L)
    (hm : 0 ≤ m) : cost (test g m) x ≤ L := by
  obtain ⟨z,hz,rfl⟩ := hq
  exact (hx.2 z hz.1).trans (add_le_add le_rfl (test_order _ hm _))

theorem duration_le (g : Fee) (m : ℝ) (x : Pair) :
    x.1 ≤ cost (test g m) x + m := by
  unfold cost test
  linarith [le_max_right (g x.2) (-m)]

theorem distance_le (hx : Wins F (test g m) x) (hq : Quote F (test g 0) L)
    (hm : 0 ≤ m) : x.1 ≤ L + m :=
  (duration_le g m x).trans (add_le_add (score_le hx hq hm) le_rfl)

theorem over_eq (hg : Monotone g) (hz : g b = 0) (hm : 0 ≤ m)
    (hq : Quote F (test g 0) L) (hx : Wins F (test g m) x) (ha : b ≤ x.2) :
    cost (test g m) x = L := by
  apply le_antisymm (score_le hx hq hm)
  have h := hq.le hx.1
  rw [cost,test_over hg hz le_rfl ha] at h
  rwa [cost,test_over hg hz hm ha]

theorem score_bound (hg : Monotone g) (hz : g b = 0) (hm : 0 ≤ m)
    (hx : Wins F (test g m) x) : Bound F b (cost (test g m) x) := by
  intro y hy ha
  apply (hx.2 y hy).trans
  exact add_le_of_nonpos_right ((test_order _ hm _).trans_eq (test_free hg hz ha))

theorem region_score : cost (test g m) x ≤ L ↔ x.1 ≤ L+m ∧ x.1 + g x.2 ≤ L := by
  unfold cost test
  rw [← le_sub_iff_add_le',max_le_iff]
  constructor <;> rintro ⟨a,c⟩ <;> constructor <;> linarith

theorem capture (hg : Monotone g) (hz : g b = 0) (hm : 0 ≤ m)
    (hq : Quote F (test g 0) L) (hx : Reports F (test g m) b x) :
    x.2 ≤ b ↔ Region g F b L m := by
  constructor
  · intro ha
    exact ⟨x,hx.1.1,ha,region_score.mp (score_le hx.1 hq hm)⟩
  rintro ⟨y,hy,ha,hc⟩
  by_contra! h
  have hv := over_eq hg hz hm hq hx.1 h.le
  have hw : Wins F (test g m) y :=
    ⟨hy,fun z hz' => (region_score.mpr hc).trans (hv.ge.trans (hx.1.2 z hz'))⟩
  exact (not_lt.mpr (hx.2 ⟨y,hw,ha⟩) h)

theorem move_to_region (hq : Quote F (test g 0) L) (hg : Monotone g)
    (hz : g b = 0) (hr : 0 < R) (hm : R*L ≤ L+m) (h : Available g F b R) :
    Region g F b L m := by
  obtain ⟨p,y,hp,hy,ha,hc⟩ := h
  exact ⟨y,hy.1,ha,((sharp hq hg hz hr).mp hc).trans hm,exposed_le hq hz hp hy ha⟩

theorem two (hg : Monotone g) (hz : g b = 0) (hr : 1 ≤ R) (hl : 0 ≤ L)
    (hq : Quote F (test g 0) L)
    (hx : Reports F (test g ((R-1)*L)) b x) :
    (x.2 ≤ b ↔ Available g F b R) ∧
    (x.2 ≤ b → Certain g F b R x.1) := by
  have hm := mul_nonneg (sub_nonneg.mpr hr) hl
  have hr' : 0 < R := by linarith
  have z : x.1 ≤ R*L := by linarith [distance_le hx.1 hq hm]
  have c := (sharp hq hg hz hr').mpr z
  exact ⟨⟨fun ha => ⟨_,x,test_allowed hg _,hx.1,ha,c⟩,
    fun av => (capture hg hz hm hq hx).mpr
      (move_to_region hq hg hz hr' (by linarith) av)⟩,fun _ => c⟩

theorem strict_capture (hg : Monotone g) (hz : g b = 0)
    (hm : 0 ≤ m) (hq : Quote F (test g 0) L)
    (hx : Wins F (test g m) x) (hy : y ∈ F)
    (hd : y.1 < L+m) (hc : y.1 + g y.2 < L) :
    x.2 < b ∧ x.1 < L+m := by
  have hs : cost (test g m) x < L := by
    apply (hx.2 y hy).trans_lt
    unfold cost test
    rw [← lt_sub_iff_add_lt',max_lt_iff]
    constructor <;> linarith
  exact ⟨lt_of_not_ge (fun h => hs.ne (over_eq hg hz hm hq hx h)),
    by linarith [duration_le g m x]⟩

end Route
