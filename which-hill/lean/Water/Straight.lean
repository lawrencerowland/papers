import Water.Book

noncomputable section
open Set Metric Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal NNReal
namespace Water.Detour
open Paired Paired.Sard

variable {K J : Set Plane} {p q r : Plane} {s t d e a b c : ℝ} {f : Plane → ℝ}

/-! Direct travel, exchange of the axes and a shortcut test. -/

def other (f : Plane → ℝ) (p : Plane) := f (p.2,p.1)

@[simp] theorem back (f : Plane → ℝ) : other (other f) = f := rfl
theorem both (p q : Plane) : span p.swap q.swap = span p q := add_comm _ _

def Trip.swap (T : Trip (dry f a) P Q d) : Trip (dry (other f) a) P Q d where
  go := Prod.swap ∘ T.go
  nonneg := T.nonneg
  start := by rw [Function.comp_apply,T.start];rfl
  stop := by rw [Function.comp_apply,T.stop];rfl
  inside t := by
    have h := (T.inside t).1
    rw [← square_eq] at h
    refine ⟨?_,(T.inside t).2⟩
    rw [← square_eq]
    exact ⟨h.2,h.1⟩
  speed x y h := (both _ _).trans_le (T.speed _ _ h)

theorem LeastTime.swap (h : LeastTime f a d) : LeastTime (other f) a d :=
  fun _ ⟨T⟩ => h _ ⟨T.swap⟩

theorem straight (h : ∀ y ∈ uIcc p.2 q.2, (p.1,y) ∈ K) (he : p.1 = q.1) :
    Nonempty (Trip K p q |p.2-q.2|) := by
  let g := fun t : ℝ => (p.1,p.2+t*(q.2-p.2))
  have hm (t) (ht : t ∈ Icc (0:ℝ) 1) : g t ∈ K := by
    apply h
    rw [mem_uIcc]
    rcases le_total p.2 q.2 with h'|h'
    · exact Or.inl ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
    exact Or.inr ⟨by nlinarith [ht.2],by nlinarith [ht.1]⟩
  have ht := clock zero_le_one hm
    (show ContinuousOn (fun t : ℝ => t*|p.2-q.2|) (Icc 0 1) by fun_prop) (by
      intro x _ y _ hxy
      simp only [g,span,sub_self,abs_zero,zero_add]
      rw [show p.2+x*(q.2-p.2)-(p.2+y*(q.2-p.2)) = (y-x)*(p.2-q.2) by ring,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hxy),sub_mul])
  rw [show g 0 = p by simp [g],show g 1 = q by simp [g,he],one_mul,zero_mul,sub_zero] at ht
  exact ht

variable {T : Trip (dry f a) P Q d}

theorem shortcut (h : LeastTime f a d) (hs : 0 ≤ s) (ht : t ≤ d)
    (U : Trip (dry f a) (T.go s) (T.go t) e) : t-s ≤ e := by
  have h₁ : Nonempty (Trip (dry f a) P (T.go s) (s-0)) := by
    simpa only [T.start] using (show Nonempty (Trip (dry f a)
      (T.go 0) (T.go s) (s-0)) from ⟨T.slice hs⟩)
  have h₂ : Nonempty (Trip (dry f a) (T.go t) Q (d-t)) := by
    simpa only [T.stop] using (show Nonempty (Trip (dry f a)
      (T.go t) (T.go d) (d-t)) from ⟨T.slice ht⟩)
  obtain ⟨A⟩ := h₁
  obtain ⟨B⟩ := h₂
  linarith [h _ ⟨(A.join U).join B⟩]

theorem obstruction (h : LeastTime f a d) (hs : 0 ≤ s) (ht : t ≤ d)
    (hx : (T.go s).1 = (T.go t).1)
    (hc : ∃ r ∈ Icc s t, (T.go r).1 ≠ (T.go s).1) :
    ∃ y ∈ uIcc (T.go s).2 (T.go t).2, f ((T.go s).1,y) < a := by
  by_contra! hn
  have hframe (z : ℝ) : T.go z ∈ strip ×ˢ strip := by
    rw [square_eq];exact (T.inside z).1
  have hd (y) (hy : y ∈ uIcc (T.go s).2 (T.go t).2) :
      ((T.go s).1,y) ∈ dry f a := by
    refine ⟨?_,hn _ hy⟩
    rw [← square_eq]
    exact ⟨(hframe s).1,ordConnected_Icc.uIcc_subset (hframe s).2 (hframe t).2 hy⟩
  obtain ⟨U⟩ := straight (p := T.go s) (q := T.go t) hd hx
  have he := shortcut (T := T) h hs ht U
  obtain ⟨r,hr,hne⟩ := hc
  have hm := T.speed _ _ hr.1
  have ho := T.speed _ _ hr.2
  unfold span at hm ho
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne.symm),abs_nonneg ((T.go r).1-(T.go t).1),
    abs_sub_le (T.go s).2 (T.go r).2 (T.go t).2]

end Water.Detour
