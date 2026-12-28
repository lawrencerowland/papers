import Certificate.Measured
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max

noncomputable section
namespace Route.Adversary
open scoped Classical

/-- A finite stock of possible climb readings. Even a completely arbitrary
real-valued function has a minimum on the relevant nonempty finite sets. -/
def mesh : ℕ → ℝ → ℝ → Finset ℝ
 | 0,A,B => {A,B}
 | n+1,A,B =>
    let w := (B-A)/9
    let group := fun C => mesh n C (C+w)
    {A,B} ∪ (group (A+1.5*w) ∪ group (A+4.75*w) ∪ group (A+8*w))

def levels (m : ℕ) (A B : ℝ) := (mesh m A B).filter (fun t => A ≤ t ∧ t ≤ B)

def High (m : ℕ) (A B : ℝ) : Menu :=
  {x | A ≤ x.1 ∧ x.1 ≤ B ∧ ∃ t ∈ levels m A B, x.2 = 412+t}

def Low (m : ℕ) (A B : ℝ) : Menu :=
  {x | 1.1*A ≤ x.1 ∧ x.1 ≤ 1.1*B ∧ ∃ t ∈ levels m A B, x.2 = 412-1.1*t}

def Zone (m : ℕ) (A B : ℝ) : Menu := High m A B ∪ Low m A B

def Old (B : ℝ) (x : Pair) :=
  B ≤ optimistic 412 1 1 x ∧ (Safe 412 1 x → 1.1*B < x.1)

def Normal (x : Pair) :=
  5 ≤ x.1 ∧ x.1 ≤ 7 ∧ 405 ≤ x.2 ∧ x.2 ≤ 418

def Blocks (p : Fee) (m : ℕ) (A B D : ℝ) (S : Menu) :=
  ∃ z ∈ Zone (m+1) A B, Old D z ∧ ∀ y ∈ S, cost p z < cost p y

def Inside (m : ℕ) (A B C D : ℝ) :=
  A ≤ C ∧ C < D ∧ D ≤ B ∧ levels m C D ⊆ levels (m+1) A B

variable {A B C D E V w t : ℝ} {p : Fee} {x : Pair} {m : ℕ}

theorem between (ht : t ∈ levels m A B) : A ≤ t ∧ t ≤ B :=
  (Finset.mem_filter.mp ht).2

theorem populated (m : ℕ) (h : A ≤ B) : (levels m A B).Nonempty := by
  refine ⟨A,Finset.mem_filter.mpr ⟨?_,le_rfl,h⟩⟩
  cases m <;> simp [mesh]

theorem Inside.smaller (hi : Inside m A B C D) : Zone m C D ⊆ Zone (m+1) A B := by
  rintro x (⟨a,b,t,ht,he⟩|⟨a,b,t,ht,he⟩)
  · exact Or.inl ⟨hi.1.trans a,b.trans hi.2.2.1,t,hi.2.2.2 ht,he⟩
  exact Or.inr ⟨by linarith [hi.1],by linarith [hi.2.2.1],t,hi.2.2.2 ht,he⟩

theorem normal (hl : 5 ≤ A) (hh : B ≤ 5.4) (hx : x ∈ Zone m A B) : Normal x := by
  rcases hx with ⟨a,b,t,ht,c⟩|⟨a,b,t,ht,c⟩ <;>
    obtain ⟨e,f⟩ := between ht <;>
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem high_min (p : Fee) (m : ℕ) (h : A ≤ B) :
    ∃ t ∈ levels m A B, ∀ x ∈ High m A B, A+p (412+t) ≤ cost p x := by
  obtain ⟨t,ht,he⟩ := (levels m A B).exists_min_image (fun t => p (412+t)) (populated m h)
  refine ⟨t,ht,?_⟩
  rintro x ⟨hd,_,s,hs,hc⟩
  rw [cost,hc]
  exact add_le_add hd (he _ hs)

theorem low_min (p : Fee) (m : ℕ) (h : A ≤ B) :
    ∃ t ∈ levels m A B, ∀ x ∈ Low m A B, 1.1*A+p (412-1.1*t) ≤ cost p x := by
  obtain ⟨t,ht,he⟩ := (levels m A B).exists_min_image (fun t => p (412-1.1*t)) (populated m h)
  refine ⟨t,ht,?_⟩
  rintro x ⟨hd,_,s,hs,hc⟩
  rw [cost,hc]
  exact add_le_add hd (he _ hs)

theorem high_either (p : Fee) (ha : 5 ≤ A) (h₁ : A+w < C) (h₂ : C+3*w < E)
    (hi : Inside m A B C (C+w)) (hj : Inside m A B E (E+w)) :
    Blocks p m A B (C+w) (High m C (C+w)) ∨
    Blocks p m A B (E+w) (High m E (E+w)) := by
  obtain ⟨s,hs,hs'⟩ := high_min p m hi.2.1.le
  obtain ⟨t,ht,ht'⟩ := high_min p m hj.2.1.le
  let d := max A (2*(C+w)-E)
  have hd : d+w < C := by
    rw [← lt_sub_iff_add_lt,max_lt_iff]
    constructor <;> linarith
  have hw : 0 < w := by linarith [hi.2.1]
  have hv : 2*(C+w) ≤ d+t := by
    linarith [le_max_right A (2*(C+w)-E),(between ht).1]
  by_cases e : d+p (412+t) < C+p (412+s)
  · left
    refine ⟨(d,412+t),Or.inl ⟨le_max_left _ _,by dsimp;linarith [hi.2.2.1],
      t,hj.2.2.2 ht,rfl⟩,⟨le_trans ?_ (le_max_right _ _),?_⟩,fun y hy =>
      e.trans_le (hs' _ hy)⟩
    · change C+w ≤ (d+1*(412+t-412))/(1+1*1)
      linarith
    simp only [Safe]
    intro h
    linarith [hi.1]
  right
  refine ⟨(E+w,412+s),Or.inl ⟨hj.1.trans hj.2.1.le,hj.2.2.1,s,hi.2.2.2 hs,rfl⟩,
    ⟨le_max_left _ _,?_⟩,fun y hy => lt_of_lt_of_le ?_ (ht' _ hy)⟩
  · simp only [Safe]
    intro h
    linarith [hi.1,(between hs).1,hj.1]
  simp only [cost]
  linarith

theorem low_either (p : Fee) (hh : B ≤ 1.1*A) (h₂ : C+2*w < E)
    (hi : Inside m A B C (C+w)) (hj : Inside m A B E (E+w)) :
    Blocks p m A B (C+w) (Low m C (C+w)) ∨
    Blocks p m A B (E+w) (Low m E (E+w)) := by
  obtain ⟨s,hs,hs'⟩ := low_min p m hi.2.1.le
  obtain ⟨t,ht,ht'⟩ := low_min p m hj.2.1.le
  obtain ⟨d,hl,hu⟩ := exists_between
    (show 1.1*(C+w) < 1.1*(C+E)/2 by linarith)
  have he : 1.1*A ≤ d := by linarith [hi.1,hi.2.1]
  have hb : d ≤ 1.1*B := by linarith [hj.2.1,hj.2.2.1,hi.2.1,hi.2.2.1]
  by_cases e : d+p (412-1.1*t) < 1.1*C+p (412-1.1*s)
  · left
    refine ⟨(d,412-1.1*t),Or.inr ⟨he,hb,t,hj.2.2.2 ht,rfl⟩,
      ⟨le_trans ?_ (le_max_left _ _),fun _ => hl⟩,fun y hy =>
      e.trans_le (hs' _ hy)⟩
    exact hi.2.2.1.trans (hh.trans he)
  right
  refine ⟨(d,412-1.1*s),Or.inr ⟨he,hb,s,hi.2.2.2 hs,rfl⟩,
    ⟨le_trans (hj.2.2.1.trans (hh.trans he)) (le_max_left _ _),?_⟩,
    fun y hy => lt_of_lt_of_le ?_ (ht' _ hy)⟩
  · simp only [Safe]
    intro hc
    linarith [(between hs).2]
  simp only [cost]
  linarith

end Route.Adversary
