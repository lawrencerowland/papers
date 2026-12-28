import Certificate.Grid
import Mathlib.Data.Set.Finite.Basic

noncomputable section
namespace Route

def scale (c : ℝ) := (c-412)/12

theorem scale_inc : Monotone scale := by
  intro a c h
  unfold scale
  linarith

theorem scale_center : scale 412 = 0 := by norm_num [scale]

def spread (p : Fee) := p 424 - p 400 - 1

def Phys (F : Menu) :=
  F.Finite ∧ ∀ x ∈ F, 0 < x.1 ∧ 400 ≤ x.2 ∧ x.2 ≤ 424

def Finds (A B t u : ℝ) (P : Prices) :=
  ∀ F : Menu, Phys F → ∀ L, A ≤ L → L ≤ B → Quote F (test scale 0) L →
    Available scale F 412 (1+t) →
    ∃ p ∈ P, ∃ x, Wins F p x ∧ x.2 ≤ 412 ∧ Near F 412 (1+u) x.1

def Fast (L : ℝ) : Pair := (L-1,424)
def Middle (L w δ : ℝ) : Pair := (L+w-δ,412-12*w)
def Slow (L v δ : ℝ) : Pair := (L+v+δ,400)
def Unseen (L e : ℝ) : Pair := (L+e,412)
def Four (L w v δ e : ℝ) : Menu :=
  {Fast L, Middle L w δ, Slow L v δ, Unseen L e}

variable {A B t u L w v δ e : ℝ} {P : Prices} {p : Fee} {x : Pair}

theorem four_cases (hx : x ∈ Four L w v δ e) :
    x = Fast L ∨ x = Middle L w δ ∨ x = Slow L v δ ∨ x = Unseen L e := by
  simpa [Four] using hx

theorem four_valid (hl : 1 < L) (hd : 0 < δ) (hw : δ < w)
    (hw' : w ≤ 1) (hv : w ≤ v) (he : 0 < e) : Phys (Four L w v δ e) := by
  refine ⟨(((Set.finite_singleton (Unseen L e)).insert (Slow L v δ)).insert (Middle L w δ)).insert (Fast L),?_⟩
  intro y hy
  rcases four_cases hy with rfl|rfl|rfl|rfl <;>
    simp only [Fast,Middle,Slow,Unseen] <;> constructor <;>
      first | linarith | (constructor <;> linarith)

theorem middle_cost (hw : 0 ≤ w) : (Middle L w δ).2 ≤ 412 := by
  simp only [Middle]
  linarith

theorem fast_zero (L : ℝ) : cost (test scale 0) (Fast L) = L := by
  norm_num [cost,test,scale,Fast]

theorem four_first (hd : 0 < δ) (hw : δ < w) (hv : w ≤ v) (he : 0 < e) :
    Quote (Four L w v δ e) (test scale 0) L := by
  have h₁ := fast_zero L
  refine ⟨Fast L,⟨by simp [Four],?_⟩,h₁⟩
  intro x hx
  rw [h₁]
  have hw₀ := hd.le.trans hw.le
  rcases four_cases hx with rfl|rfl|rfl|rfl
  · exact h₁.ge
  · rw [cost,test_free scale_inc scale_center (middle_cost hw₀)]
    simp only [Middle]
    linarith
  · norm_num [Slow,cost,test,scale]
    linarith
  · norm_num [Unseen,cost,test,scale]
    linarith

theorem four_second (hd : 0 < δ) (hw : δ < w) (hv : w ≤ v) (he : 0 < e) :
    Wins (Four L w v δ e) (test scale w) (Middle L w δ) ∧
    ∀ x ∈ Four L w v δ e, x ≠ Middle L w δ →
      cost (test scale w) (Middle L w δ) < cost (test scale w) x := by
  have m : cost (test scale w) (Middle L w δ) = L-δ := by
    have hi : scale (412-12*w) = -w := by unfold scale; ring
    simp only [cost,test,Middle,hi,max_self]
    ring
  have s : ∀ x ∈ Four L w v δ e, x ≠ Middle L w δ →
      cost (test scale w) (Middle L w δ) < cost (test scale w) x := by
    intro x hx hn
    rw [m]
    rcases four_cases hx with rfl|rfl|rfl|rfl
    · have h₀ : scale 424 ≤ test scale w 424 := le_max_left _ _
      rw [show scale 424 = 1 by norm_num [scale]] at h₀
      simp only [cost,Fast]
      linarith
    · exact (hn rfl).elim
    · have h₀ : -w ≤ test scale w 400 := le_max_right _ _
      simp only [cost,Slow]
      linarith
    · simp only [cost,Unseen,test_at scale_center (hd.le.trans hw.le)]
      linarith
  refine ⟨⟨by simp [Four],?_⟩,s⟩
  intro y hy
  by_cases a : y = Middle L w δ
  · exact le_of_eq (congrArg (cost (test scale w)) a.symm)
  exact (s y hy a).le

theorem four_available (ht : 0 < t) (hd : 0 < δ) (hw : δ < t*L)
    (hv : t*L ≤ v) (he : 0 < e) : Available scale (Four L (t*L) v δ e) 412 (1+t) := by
  have q := four_first (L := L) hd hw hv he
  refine ⟨test scale (t*L),Middle L (t*L) δ,test_allowed scale_inc _,
    (four_second hd hw hv he).1,middle_cost (hd.le.trans hw.le),?_⟩
  apply (sharp q scale_inc scale_center (by linarith : 0 < 1+t)).mpr
  simp only [Middle]
  linarith

theorem unseen_loses (hp : Allowed scale p) (he : 0 < e) :
    ¬ Wins (Four L w v δ e) p (Unseen L e) := by
  intro h
  have k := h.2 (Fast L) (by simp [Four])
  have d := hp.2 412 424 (by norm_num)
  simp only [cost,Unseen,Fast] at k
  unfold scale at d
  linarith

theorem exposes_window (hp : Allowed scale p) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hx : Wins (Four L w v δ e) p (Middle L w δ)) :
    w-δ ≤ spread p ∧ spread p ≤ v+2*δ := by
  have a := hx.2 (Fast L) (by simp [Four])
  have b := hx.2 (Slow L v δ) (by simp [Four])
  have l := hp.1 (show 400 ≤ 412-12*w by linarith)
  have r := hp.2 (412-12*w) 424 (by linarith)
  simp only [cost,Middle,Fast,Slow] at a b
  unfold scale at r
  unfold spread
  constructor <;> linarith

theorem need_window (hp : Allowed scale p) (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 < e)
    (he' : (1+u)*e < δ) (hx : Wins (Four L w (u*L) δ e) p x)
    (ha : x.2 ≤ 412) (hnear : Near (Four L w (u*L) δ e) 412 (1+u) x.1) :
    w-δ ≤ spread p ∧ spread p ≤ u*L+2*δ := by
  rcases four_cases hx.1 with rfl|rfl|rfl|rfl
  · norm_num [Fast] at ha
  · exact exposes_window hp hw hw' hx
  · have h := hnear (Unseen L e) (by simp [Four]) (by norm_num [Unseen])
    simp only [Slow,Unseen] at h
    linarith
  exact (unseen_loses hp he hx).elim

end Route
