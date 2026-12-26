import Detours.Boundary

noncomputable section
open Set Filter Topology Metric MeasureTheory Real TwoSummits
open scoped ENNReal ContDiff NNReal
open Paired Paired.Sard Water Water.Detour
namespace Detours
namespace Jump

variable {η K s d u : ℝ} {N : ℕ} {f : Plane → ℝ}

def lane (f : Plane → ℝ) (s u : ℝ) (x : ℕ → Plane) (n : ℕ) :=
  {p ∈ Water.Detour.dry f s | p ∈ bad f s u → ∀ i < n, u ≤ dist p (x i)}

theorem Scale.clean (H : Control f K) (h : Scale (law f) K s η N u)
    (hs : s ∈ Ioo (200:ℝ) 400) (hx : crosses f s d) :
    Nonempty (Trip (allow f s (bad f s u)) P Q (d+η)) := by
  by_contra hn
  have hu := h.lo
  have ha := pos_a N
  let cost := 8*(a N*u)
  have hc : 0 ≤ cost := by unfold cost;positivity
  have step (n : ℕ) (hn' : n ≤ N) :
      ∃ x : ℕ → Plane, (∀ i < n, x i ∈ bad f s u) ∧
        (∀ i < n, ∀ j < i, u ≤ dist (x i) (x j)) ∧
        Nonempty (Trip (lane f s u x n) P Q (d+n*cost)) := by
    induction n with
    | zero =>
      refine ⟨fun _ => P,by simp,by simp,?_⟩
      have he : lane f s u (fun _ => P) 0 = Water.Detour.dry f s := by
        ext p; simp [lane]
      rw [he,Nat.cast_zero,zero_mul,add_zero]
      exact hx
    | succ n ih =>
      obtain ⟨x,hx₁,hx₂,hT⟩ := ih (by omega)
      let T := hT.some
      have hit : ∃ z ∈ Icc 0 (d+n*cost), T.go z ∈ bad f s u := by
        by_contra! ht
        have hh := restrict_to (J:=allow f s (bad f s u)) T T.nonneg
          (fun z hz => ⟨(T.inside z).1,ht z hz⟩)
        rw [T.start,T.stop,sub_zero] at hh
        apply hn
        exact Water.Detour.slow hh.some (add_le_add_left
          ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show n ≤ N by omega)) hc).trans h.cost) _)

      obtain ⟨z,hz,hp⟩ := hit
      let p := T.go z
      let y := Function.update x n p
      have hy (i : ℕ) (hi : i < n) : y i = x i := Function.update_of_ne hi.ne _ _
      have hy' : y n = p := Function.update_self .. 
      refine ⟨y,?_,?_,?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
        · rw [hy i hi]; exact hx₁ _ hi
        rw [hy']; exact hp
      · intro i hi j hj
        rw [hy j (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
        · rw [hy i hi];exact hx₂ i hi j hj
        rw [hy']
        exact (T.inside z).2 hp j hj
      obtain ⟨r,hr,hF,hE⟩ := h.circle H hs hp
      obtain ⟨h₁,h₂⟩ := h.ends H hs hp
      have hb : Nonempty (Trip (lane f s u y (n+1)) P Q (d+n*cost+8*r)) := by
        apply stretch T (p:=p) ⟨z,hz,rfl⟩ (hu.trans_le hr.1) (hr.2.trans_lt h₁)
          (hr.2.trans_lt h₂)
        · intro w hw hd
          refine ⟨hw.1,?_⟩
          intro hw' i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
          · rw [hy i hi];exact hw.2 hw' i hi
          rw [hy'];exact hr.1.trans hd
        intro w hw v _ hw' hv
        let J := (perimeter (hu.trans_le hr.1) hw' hv).some
        refine ⟨⟨J.go,J.nonneg,J.start,J.stop,?_,J.speed⟩⟩
        intro t
        have hh := clear_band H.hill hw.1.2 J hE t
        exact ⟨⟨hF (J.inside _),by linarith [sq_nonneg u]⟩,
          fun h' => (hh.not_ge h'.2.1).elim⟩
      apply Water.Detour.slow hb.some
      rw [Nat.cast_succ]
      unfold cost
      linarith [hr.2]
  obtain ⟨x,hx₁,hx₂,_⟩ := step N le_rfl
  exact h.crowd H hs x hx₁ hx₂

end Jump
end Detours
