import CheckL
/- This file is for the run against the full, unmodified K18-FMAll.lean.
   In that run CheckL.lean imports K18 in place of the interface excerpt.
   No claims are made about derivations in a stronger system. -/
namespace External
open Programme.Run3.LX Programme.Run3.HOLX Programme.Run3.SepV2.V2
open Programme.ThCanon

-- The extra existential built into withNE means “there is an individual”,
-- not the modal property NE. Our model even has one actual individual.
theorem not_derivable :
    ¬ DC (withNE theory) [.w] [] (.holds (emb nilR iv) var0) := by
  exact fun d => no_iv (sound_complete_all.mp d)

theorem no_collapse_derivation :
    ¬ DC (withNE theory) [.w] [] (.holds (emb nilR mc) var0) := by
  exact fun d => no_mc (sound_complete_all.mp d)

end External
#print axioms External.not_derivable
#print axioms External.no_collapse_derivation

namespace External
open Programme.Run3 Programme.Run3.LX Programme.Run3.HOLX Programme.Run3.SepV2.V2
open Programme.ThCanon
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def addTwo (p : Tm [] .s) := theory p ∨ p = K1.Ax1GenTwo

variable {W : Type} (M : VM W) (L : LGen M)
abbrev trueAt (p : Tm [] .s) (w : W) := M.pr (L.ev p ()) w

-- Only the three displayed hypotheses are needed for seriality.
theorem accessible (w : W) (a : trueAt M L ax2a w)
    (b : trueAt M L ax3 w) (c : trueAt M L ax4 w) : ∃ v, M.R w v := by
  apply Classical.byContradiction
  intro none
  let X := L.ev (eT : Tm [] tp) ()
  let Y := L.ev (Tm.lam (.neg (.app x1 x0)) : Tm [tp] tp) (X,())
  have p : M.pr (M.ap M.P X) w := by
    unfold trueAt ax3 Pos at b
    rw [L.app,L.pos] at b
    exact b
  have q : M.pr (M.ap M.P Y) w := by
    unfold trueAt ax4 at c
    rw [L.all] at c
    have c' := c X
    rw [L.all] at c'
    have c'' := c' Y
    simp only [L.imp,Pos,L.app,L.var,Var.vget,L.pos,L.box] at c''
    exact c'' p fun v r => (none ⟨v,r⟩).elim
  unfold trueAt ax2a at a
  rw [L.all] at a
  have k := a X
  rw [L.and] at k
  have t := k.2
  rw [L.neg,L.and] at t
  apply t
  simp only [Pos,L.app,L.var,Var.vget,L.pos]
  exact ⟨p,q⟩

theorem data_of_two (ne : Nonempty (M.C .e)) (h : ∀ p, addTwo p → ∀ u, trueAt M L p u) :
    ∀ p, K1.T2 p → ∀ u, trueAt M L p u := by
  intro p hp u
  cases hp with
  | ax2a => exact h ax2a (.inl (.inr (.inl rfl))) u
  | ax3 => exact h ax3 (.inl (.inr (.inr (.inr (.inl rfl))))) u
  | ax4 => exact h ax4 (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) u
  | two => exact h _ (.inr rfl) u
  | ne =>
    obtain ⟨x⟩ := ne
    exact (L.ex (Γ := []) .e .top () u).mpr ⟨x,(L.top (Γ := [.e]) (x,()) u).mpr trivial⟩
  | ax2b => exact h ax2b (.inl (.inr (.inr (.inl rfl)))) u

theorem plus_two : ValidV4 addTwo iv := by
  intro W M L ne h w
  have all := data_of_two M L ne h
  obtain ⟨v,r⟩ := accessible M L w (all _ .ax2a w) (all _ .ax3 w) (all _ .ax4 w)
  have g := (V4.k1_valid_v4 M L all v).2.2
  unfold iv
  rw [L.neg,L.box]
  intro t
  have n := t v r
  rw [L.neg] at n
  apply n
  unfold exG
  unfold K1.ExG K1.God at g
  rw [L.exE] at g ⊢
  obtain ⟨x,ex,gx⟩ := g
  refine ⟨x,ex,?_⟩
  rw [L.app,L.lam,L.var] at gx
  simp only [L.all,L.imp,K1.Pos,Pos,L.app,L.var,L.pos,Var.vget] at gx ⊢
  exact gx

theorem plus_two_mc : ValidV4 addTwo mc := by
  intro W M L ne h w
  exact (V4.k1_valid_v4 M L (data_of_two M L ne h) w).2.1

theorem derivable_with_two :
    DC (withNE addTwo) [.w] [] (.holds (emb nilR iv) var0) ∧
    DC (withNE addTwo) [.w] [] (.holds (emb nilR mc) var0) :=
  ⟨sound_complete_all.mpr plus_two,sound_complete_all.mpr plus_two_mc⟩

end External
#print axioms External.accessible
#print axioms External.plus_two
#print axioms External.derivable_with_two

namespace External
open Programme.Run3 Programme.Run3.LX
open Punctured Cylinders

-- On this very model the collection P contains at least two properties,
-- the universally true property and the test for bit zero being off.
theorem two_members (w : World) : ¬ holds K1.Ax1GenTwo w := by
  let t := realize ⟨fun _ => True,0,fun _ _ _ => Iff.rfl⟩
  let z := realize ⟨coord 0 false,test 0 false⟩
  have ht : Cylinders.Pos (trace t) := ⟨0, fun _ _ => trivial⟩
  have hz : Cylinders.Pos (trace z) :=
    ⟨1,fun v h => h 0 (Nat.lt_succ_self 0)⟩
  have nz : t ≠ z := by
    intro e
    have a : trace t (spike 0) := trivial
    rw [e] at a
    change (spike 0).val 0 = false at a
    simp [spike] at a
  intro h
  have p := h scene.P ((denote (Binary.gl (Γ := []))).run ())
    (fun k => k t fun j => j z ⟨ht,hz,nz⟩)
    (fun _ hx => hx) (fun _ _ _ => ⟨fun x => x,fun x => x⟩)
  obtain ⟨v,g⟩ := possible p
  exact noG v (fun q a hp => g (realize ⟨q,a⟩) hp)

end External
#print axioms External.two_members
