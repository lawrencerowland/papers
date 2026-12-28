import Certificate.Two
import Mathlib.Data.Finset.Max

noncomputable section
namespace Route

abbrev Prices := Finset Fee
abbrev Answers := Fee → Pair

def Readings (F : Menu) (b : ℝ) (P : Prices) (X : Answers) :=
  ∀ p ∈ P, Reports F p b (X p)

def Certified (b A u : ℝ) (P : Prices) (X : Answers) (q : Fee) :=
  q ∈ P ∧ (X q).2 ≤ b ∧
    ∀ G, Bound G b A → (∀ p ∈ P, Wins G p (X p)) → Near G b (1+u) (X q).1

def Works (g : Fee) (b A B t u : ℝ) (P : Prices) :=
  ∀ (F : Menu) (L : ℝ), A ≤ L → L ≤ B → Quote F (test g 0) L →
    Available g F b (1+t) → ∀ X, Readings F b P X → ∃ q, Certified b A u P X q

def Covers (A B t u : ℝ) (M : Finset ℝ) :=
  ∀ L, A ≤ L → L ≤ B → ∃ m ∈ M, t*L ≤ m ∧ m ≤ u*L

open scoped Classical in
def batch (g : Fee) (M : Finset ℝ) : Prices := M.image (test g)

def FirstFit (g : Fee) (b : ℝ) (M : Finset ℝ) (X : Answers) (m : ℝ) :=
  m ∈ M ∧ (X (test g m)).2 ≤ b ∧ ∀ n ∈ M, (X (test g n)).2 ≤ b → m ≤ n

variable {g p : Fee} {F G : Menu} {b A B L R m n t u : ℝ}
variable {M : Finset ℝ} {X : Answers}

theorem in_batch (g : Fee) (h : m ∈ M) : test g m ∈ batch g M := by
  classical
  exact Finset.mem_image_of_mem _ h

theorem batch_size (g : Fee) (M : Finset ℝ) : (batch g M).card ≤ M.card := by
  classical
  exact Finset.card_image_le

theorem batch_allowed (hg : Monotone g) (hp : p ∈ batch g M) : Allowed g p := by
  classical
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hp
  exact test_allowed hg m

theorem fit_exists (g : Fee) (b : ℝ) (X : Answers)
    (h : ∃ m ∈ M, (X (test g m)).2 ≤ b) : ∃ m, FirstFit g b M X m := by
  classical
  let S := M.filter (fun n => (X (test g n)).2 ≤ b)
  obtain ⟨n,hn,ha⟩ := h
  have ne : S.Nonempty := ⟨n,Finset.mem_filter.mpr ⟨hn,ha⟩⟩
  have e := Finset.mem_filter.mp (S.min'_mem ne)
  exact ⟨S.min' ne,e.1,e.2,fun j hj hj' => S.min'_le j (Finset.mem_filter.mpr ⟨hj,hj'⟩)⟩

theorem small_margin (hg : Monotone g) (hz : g b = 0)
    (hu : 0 ≤ u) (hm : 0 ≤ m) (ha : m ≤ u*A)
    (hA : Bound G b A) {x : Pair} (hx : Wins G (test g m) x) :
    Near G b (1+u) x.1 := by
  intro y hy hc
  have h := score_bound hg hz hm hx y hy hc
  have i := mul_le_mul_of_nonneg_left (hA y hy hc) hu
  linarith [duration_le g m x]

theorem first_certified (hg : Monotone g) (hz : g b = 0)
    (ht : 0 < t) (hu : t ≤ u) (hL : A ≤ L) (hB : L ≤ B)
    (hn : ∀ n ∈ M, 0 ≤ n) (hc : Covers A B t u M)
    (hq : Quote F (test g 0) L) (hs : Available g F b (1+t))
    (hx : Readings F b (batch g M) X) (hf : FirstFit g b M X m) :
    Certified b A u (batch g M) X (test g m) := by
  have hw := hx _ (in_batch g hf.1)
  have hm := hn m hf.1
  refine ⟨in_batch g hf.1,hf.2.1,?_⟩
  intro G hG he
  rcases le_or_gt m (u*A) with lo|hi
  · exact small_margin hg hz (ht.le.trans hu) hm lo hG (he _ (in_batch g hf.1))
  obtain ⟨a,ha,_,ha'⟩ := hc A le_rfl (hL.trans hB)
  have h₀ := hx _ (in_batch g ha)
  have h₁ : b < (X (test g a)).2 := by
    by_contra! hn'
    exact (not_lt.mpr (hf.2.2 a ha hn')) (ha'.trans_lt hi)
  have h₂ := over_eq hg hz (hn _ ha) hq h₀.1 h₁.le
  have h₃ := score_bound hg hz (hn _ ha) (he _ (in_batch g ha))
  rw [h₂] at h₃
  obtain ⟨r,hr,hr₁,hr₂⟩ := hc L hL hB
  have h₄ := move_to_region hq hg hz (by linarith : 0 < 1+t)
    (by linarith : (1+t)*L ≤ L+r) hs
  have h₅ := (capture hg hz (hn _ hr) hq (hx _ (in_batch g hr))).mpr h₄
  have h₆ := hf.2.2 r hr h₅
  apply near_of_bound h₃ (by linarith)
  linarith [distance_le hw.1 hq hm]

theorem cover_works (hg : Monotone g) (hz : g b = 0)
    (ht : 0 < t) (hu : t ≤ u) (hn : ∀ n ∈ M, 0 ≤ n)
    (hc : Covers A B t u M) : Works g b A B t u (batch g M) := by
  intro F L hL hB hq hs X hx
  obtain ⟨r,hr,hr₁,_⟩ := hc L hL hB
  have h₁ := move_to_region hq hg hz (by linarith : 0 < 1+t)
    (by linarith : (1+t)*L ≤ L+r) hs
  have h₂ := (capture hg hz (hn _ hr) hq (hx _ (in_batch g hr))).mpr h₁
  obtain ⟨m,hf⟩ := fit_exists g b X ⟨r,hr,h₂⟩
  exact ⟨_,first_certified hg hz ht hu hL hB hn hc hq hs hx hf⟩

end Route
