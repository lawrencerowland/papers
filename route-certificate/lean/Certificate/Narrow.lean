import Certificate.Boxes
import Mathlib.Tactic.Tauto

noncomputable section
namespace Route.Adversary

variable {A B C D w : ℝ} {p : Fee} {m : ℕ}

theorem three_places (h₁ h₂ h₃ j₁ j₂ j₃ : Prop)
    (a : h₁ ∨ h₂) (b : h₁ ∨ h₃) (c : h₂ ∨ h₃)
    (d : j₁ ∨ j₂) (e : j₁ ∨ j₃) (f : j₂ ∨ j₃) :
    h₁ ∧ j₁ ∨ h₂ ∧ j₂ ∨ h₃ ∧ j₃ := by tauto

theorem inside_of_group (m : ℕ) (hab : A < B) (hw : w = (B-A)/9)
    (e : C=A+1.5*w ∨ C=A+4.75*w ∨ C=A+8*w) :
    Inside m A B C (C+w) := by
  classical
  have h₁ : A ≤ C := by rcases e with h|h|h <;> linarith
  have h₂ : C+w ≤ B := by rcases e with h|h|h <;> linarith
  refine ⟨h₁,by linarith,h₂,?_⟩
  intro t ht
  obtain ⟨ht',hl,hr⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨?_,h₁.trans hl,hr.trans h₂⟩
  rw [mesh,← hw]
  apply Finset.mem_union_right
  rcases e with rfl|rfl|rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ht')
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ ht')
  exact Finset.mem_union_right _ ht'

theorem combine (h : Blocks p m A B D (High m C D))
    (j : Blocks p m A B D (Low m C D)) : Blocks p m A B D (Zone m C D) := by
  obtain ⟨x,hx,hx',hx''⟩ := h
  obtain ⟨y,hy,hy',hy''⟩ := j
  rcases le_total (cost p x) (cost p y) with e|e
  · refine ⟨x,hx,hx',?_⟩
    rintro z (hz|hz)
    · exact hx'' _ hz
    exact e.trans_lt (hy'' _ hz)
  refine ⟨y,hy,hy',?_⟩
  rintro z (hz|hz)
  · exact e.trans_lt (hx'' _ hz)
  exact hy'' _ hz

theorem narrow (p : Fee) (m : ℕ) (ha : 5 ≤ A) (hb : B ≤ 5.4) (hab : A < B) :
    ∃ C D, Inside m A B C D ∧ D-C = (B-A)/9 ∧ Blocks p m A B D (Zone m C D) := by
  let w := (B-A)/9
  let U := A+1.5*w
  let V := A+4.75*w
  let W := A+8*w
  have hw : 0 < w := by dsimp [w];linarith
  have hh : B ≤ 1.1*A := by linarith
  have u := inside_of_group (A:=A) (B:=B) (C:=U) (w:=w) m hab rfl (Or.inl rfl)
  have v := inside_of_group (A:=A) (B:=B) (C:=V) (w:=w) m hab rfl (Or.inr (Or.inl rfl))
  have z := inside_of_group (A:=A) (B:=B) (C:=W) (w:=w) m hab rfl (Or.inr (Or.inr rfl))
  have h₁ := high_either p ha (by dsimp [U];linarith) (by dsimp [U,V];linarith) u v
  have h₂ := high_either p ha (by dsimp [U];linarith) (by dsimp [U,W];linarith) u z
  have h₃ := high_either p ha (by dsimp [V];linarith) (by dsimp [V,W];linarith) v z
  have j₁ := low_either p hh (by dsimp [U,V];linarith) u v
  have j₂ := low_either p hh (by dsimp [U,W];linarith) u z
  have j₃ := low_either p hh (by dsimp [V,W];linarith) v z
  rcases three_places _ _ _ _ _ _ h₁ h₂ h₃ j₁ j₂ j₃ with h|h|h
  · exact ⟨_,_,u,by dsimp [w];ring,combine h.1 h.2⟩
  · exact ⟨_,_,v,by dsimp [w];ring,combine h.1 h.2⟩
  exact ⟨_,_,z,by dsimp [w];ring,combine h.1 h.2⟩

end Route.Adversary
