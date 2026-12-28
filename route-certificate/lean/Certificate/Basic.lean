import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Route

abbrev Pair := ℝ × ℝ
abbrev Menu := Set Pair
abbrev Fee := ℝ → ℝ

def cost (p : Fee) (x : Pair) := x.1 + p x.2

def Wins (F : Menu) (p : Fee) (x : Pair) :=
  x ∈ F ∧ ∀ y ∈ F, cost p x ≤ cost p y

def Quote (F : Menu) (p : Fee) (v : ℝ) :=
  ∃ x, Wins F p x ∧ cost p x = v

def Allowed (g p : Fee) :=
  Monotone p ∧ ∀ a d : ℝ, a ≤ d → p d - p a ≤ g d - g a

def test (g : Fee) (m c : ℝ) := max (g c) (-m)

def Reports (F : Menu) (p : Fee) (b : ℝ) (x : Pair) :=
  Wins F p x ∧ ((∃ y, Wins F p y ∧ y.2 ≤ b) → x.2 ≤ b)

def Same (g : Fee) (F G : Menu) :=
  ∀ p, Allowed g p → ∀ x, Wins F p x ↔ Wins G p x

def Bound (F : Menu) (b d : ℝ) :=
  ∀ y ∈ F, y.2 ≤ b → d ≤ y.1

def Near (F : Menu) (b R d : ℝ) :=
  ∀ y ∈ F, y.2 ≤ b → d ≤ R*y.1

def Certain (g : Fee) (F : Menu) (b R d : ℝ) :=
  ∀ G : Menu, Same g F G → Near G b R d

def Available (g : Fee) (F : Menu) (b R : ℝ) :=
  ∃ p x, Allowed g p ∧ Wins F p x ∧ x.2 ≤ b ∧ Certain g F b R x.1

def Region (g : Fee) (F : Menu) (b L m : ℝ) :=
  ∃ x ∈ F, x.2 ≤ b ∧ x.1 ≤ L+m ∧ x.1 + g x.2 ≤ L

def addCap (F : Menu) (b s : ℝ) : Menu :=
  {y | y ∈ F ∨ (s ≤ y.1 ∧ b ≤ y.2)}

variable {g p q : Fee} {F G : Menu} {x y : Pair} {b d L R s m n : ℝ}

theorem Wins.quote (hx : Wins F p x) : Quote F p (cost p x) := ⟨x,hx,rfl⟩

theorem Quote.le (h : Quote F p L) (hy : y ∈ F) : L ≤ cost p y := by
  obtain ⟨_,hx,rfl⟩ := h
  exact hx.2 y hy

theorem Quote.same (h : Quote F p L) (hp : Allowed g p) (e : Same g F G) :
    Quote G p L := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ((e p hp x).mp hx).quote

theorem report_exists (hx : Wins F p x) (b : ℝ) : ∃ y, Reports F p b y := by
  by_cases h : ∃ y, Wins F p y ∧ y.2 ≤ b
  · obtain ⟨y,hy,ha⟩ := h
    exact ⟨y,hy,fun _ => ha⟩
  exact ⟨x,hx,fun e => (h e).elim⟩

theorem test_allowed (hg : Monotone g) (m : ℝ) : Allowed g (test g m) := by
  constructor
  · intro a d h
    exact max_le_max (hg h) le_rfl
  intro a d h
  unfold test
  rcases le_total (g d) (-m) with hd|hd
  · rw [max_eq_right hd, max_eq_right ((hg h).trans hd)]
    linarith [hg h]
  rw [max_eq_left hd]
  linarith [le_max_left (g a) (-m)]

theorem test_at (hz : g b = 0) (hm : 0 ≤ m) : test g m b = 0 := by
  rw [test,hz,max_eq_left (by linarith : -m ≤ 0)]

theorem test_free (hg : Monotone g) (hz : g b = 0) (hc : s ≤ b) :
    test g 0 s = 0 := by
  rw [test,neg_zero,max_eq_right ((hg hc).trans_eq hz)]

theorem test_over (hg : Monotone g) (hz : g b = 0) (hm : 0 ≤ m) (hc : b ≤ s) :
    test g m s = g s := by
  rw [test,max_eq_left (by linarith [hg hc] : -m ≤ g s)]

theorem test_order (g : Fee) (hm : m ≤ n) (s : ℝ) :
    test g n s ≤ test g m s := max_le_max le_rfl (neg_le_neg hm)

theorem Quote.bound (hg : Monotone g) (hz : g b = 0) (h : Quote F (test g 0) L) :
    Bound F b L := by
  intro y hy ha
  have v := h.le hy
  rwa [cost,test_free hg hz ha,add_zero] at v

theorem Allowed.ceiling (hp : Allowed g p) (hz : g b = 0) (c : ℝ) :
    p c - p b ≤ test g 0 c := by
  rcases le_total c b with h|h
  · exact (sub_nonpos.mpr (hp.1 h)).trans (by simp [test])
  have hi := hp.2 b c h
  rw [hz,sub_zero] at hi
  exact hi.trans (le_max_left _ _)

theorem fee_lower_ceiling (hq : Quote F (test g 0) L) (hz : g b = 0)
    (hp : Allowed g p) (hx : Wins F p x) : cost p x - p b ≤ L := by
  obtain ⟨y,hy,rfl⟩ := hq
  have h := hx.2 y hy.1
  unfold cost at *
  linarith [hp.ceiling hz y.2]

theorem exposed_le (hq : Quote F (test g 0) L) (hz : g b = 0)
    (hp : Allowed g p) (hx : Wins F p x) (ha : x.2 ≤ b) : x.1 + g x.2 ≤ L := by
  have h := fee_lower_ceiling hq hz hp hx
  unfold cost at h
  linarith [hp.2 x.2 b ha]

theorem added_never_wins (hq : Quote F (test g 0) L) (hz : g b = 0)
    (hs : L < s) (hp : Allowed g p) (hy : s ≤ y.1 ∧ b ≤ y.2) :
    ∃ x ∈ F, cost p x < cost p y := by
  obtain ⟨x,hx,rfl⟩ := hq
  refine ⟨x,hx.1,?_⟩
  unfold cost at *
  linarith [hy.1,hp.1 hy.2,hp.ceiling hz x.2]

theorem same_add (hq : Quote F (test g 0) L) (hz : g b = 0) (hs : L < s) :
    Same g F (addCap F b s) := by
  intro p hp x
  constructor
  · intro hx
    refine ⟨Or.inl hx.1,?_⟩
    intro y hy
    rcases hy with hy|hy
    · exact hx.2 y hy
    obtain ⟨z,hz',hl⟩ := added_never_wins hq hz hs hp hy
    exact (hx.2 z hz').trans hl.le
  intro hx
  have h : x ∈ F := by
    rcases hx.1 with hh|hh
    · exact hh
    obtain ⟨z,hz',hl⟩ := added_never_wins hq hz hs hp hh
    exact (not_lt.mpr (hx.2 z (Or.inl hz')) hl).elim
  exact ⟨h,fun y hy => hx.2 y (Or.inl hy)⟩

theorem near_of_bound (h : Bound F b L) (hr : 0 ≤ R) (hd : d ≤ R*L) : Near F b R d :=
  fun y hy ha => hd.trans (mul_le_mul_of_nonneg_left (h y hy ha) hr)

theorem hidden (hq : Quote F (test g 0) L) (hz : g b = 0)
    (hr : 0 < R) (hd : R*L < d) :
    ∃ s, L < s ∧ R*s < d ∧ Same g F (addCap F b s) ∧ (s,b) ∈ addCap F b s := by
  obtain ⟨s,h₁,h₂⟩ := exists_between ((lt_div_iff₀' hr).mpr hd)
  exact ⟨s,h₁,(lt_div_iff₀' hr).mp h₂,same_add hq hz h₁,Or.inr ⟨le_rfl,le_rfl⟩⟩

theorem sharp (hq : Quote F (test g 0) L) (hg : Monotone g) (hz : g b = 0)
    (hr : 0 < R) : Certain g F b R d ↔ d ≤ R*L := by
  constructor
  · intro c
    by_contra! h
    obtain ⟨s,_,hs,e,hmem⟩ := hidden hq hz hr h
    exact (not_lt.mpr (c _ e _ hmem le_rfl) hs)
  intro hd G hG
  exact near_of_bound ((hq.same (test_allowed hg 0) hG).bound hg hz) hr.le hd

end Route
