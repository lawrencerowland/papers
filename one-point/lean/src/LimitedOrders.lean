import MissesEveryDay
/-! A syndetic family of positive dates still has a syndetic subfamily on which badge readings use a bounded set of digits. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}
variable {U V : Set RowState} {r l u : ℕ}

def readSize (i : ℕ) := (choose menu_exists i.unpair.1).1 + 1

theorem least_order (z : 0 < t) (w : t < 2^n) :
    ∃ i < n, 2^i ∣ t ∧ ∃ F, Motion F ∧
      ∀ y : Dressed, tiles n t y = printBadge (readSize i) (F y.1) := by
  induction n generalizing t with
  | zero => rw [pow_zero] at w;omega
  | succ n ih =>
    rw [tiles]
    split
    · next a =>
      obtain ⟨i,l,p,b⟩ := ih z a
      exact ⟨i,by omega,p,b⟩
    · next a =>
      rw [pow_succ] at w
      by_cases h : t = 2^n
      · subst t
        rw [Nat.sub_self,tiles_zero]
        exact ⟨n,by omega,dvd_refl _,_,(execute_ok (choose menu_exists n.unpair.1).2).1,
          fun _ => rfl⟩
      · obtain ⟨i,l,p,F,f,r⟩ := ih (t:=t-2^n) (by omega) (by omega)
        have v := Nat.dvd_add p (pow_dvd_pow 2 l.le)
        rw [Nat.sub_add_cancel (by omega)] at v
        refine ⟨i,by omega,v,_,f.comp (execute_ok (choose menu_exists n.unpair.1).2).1,
          fun y => ?_⟩
        rw [comp_apply,r]
        rfl

theorem skip_high {P : ℕ → Prop} (a : Often P) :
    ∃ k : ℕ, Often (fun t => P t ∧ ¬2^k ∣ t) := by
  obtain ⟨m,g⟩ := a
  refine ⟨m+1,2*m+1,fun b => ?_⟩
  obtain ⟨t,l,h,w⟩ := g b
  by_cases d : 2^(m+1) ∣ t
  · obtain ⟨s,r,v,q⟩ := g (t+1)
    refine ⟨s,by omega,by omega,q,fun j => ?_⟩
    have e := Nat.le_of_dvd (show 0 < s-t by omega) (Nat.dvd_sub (by omega) j d)
    have p := Nat.lt_two_pow (m+1)
    omega
  · exact ⟨t,l,by omega,w,d⟩

theorem limit_reader {P : ℕ → Prop} (a : Often P) (p : ∀ t, P t → 0 < t) :
    ∃ b : ℕ, Often (fun t => P t ∧ ∃ d > 0, reach d ≤ b ∧
      ∃ F, Motion F ∧ ∀ v : Dressed, sequenceOf v t = printBadge d (F v.1)) := by
  obtain ⟨k,h⟩ := skip_high a
  refine ⟨(Finset.range k).sup (reach ∘ readSize),h.weaken fun t e => ?_⟩
  obtain ⟨i,_,v,g⟩ := least_order (p _ e.1) (Nat.lt_two_pow t)
  have w : i < k := lt_of_not_ge fun j => e.2 (dvd_trans (pow_dvd_pow 2 j) v)
  exact ⟨e.1,readSize i,Nat.succ_pos _,Finset.le_sup (f:=reach ∘ readSize)
    (Finset.mem_range.mpr w),g⟩

theorem high_quiet (j : reach d ≤ i) : badgeCode d (dot i) = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  simp [dot,((reach_high w).trans_le j).ne]
end
end Lens

#print axioms Lens.least_order
#print axioms Lens.skip_high
#print axioms Lens.limit_reader
#print axioms Lens.high_quiet
