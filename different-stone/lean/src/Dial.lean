import Rotors
import Mathlib.GroupTheory.Perm.Fin

/- A cyclic installation realizes the bound with a single generator.
   The world count is the least even integer ≥ q. -/
open Equiv Equiv.Perm Finset TheoremIV Bearer
open scoped Classical
namespace Trays
namespace Dial
open Instruments Rotors
variable {q : ℕ}

def stop (hq : 0 < q) : Fin (q+1) :=
  ⟨2*((q+1)/2)-1,by omega⟩

theorem stopped (hq : 0 < q) : stop hq ≠ 0 := by
  intro e
  have eq := congrArg Fin.val e
  change 2*((q+1)/2)-1 = 0 at eq
  omega

noncomputable def turn (hq : 0 < q) : Turn q := Fin.cycleRange (stop hq)
noncomputable abbrev Positions (hq : 0 < q) := ↥(Subgroup.zpowers (turn hq))
noncomputable def dial (hq : 0 < q) : Positions hq →* Turn q :=
  (Subgroup.zpowers (turn hq)).subtype

theorem length (hq : 0 < q) : Fintype.card (Positions hq) = 2*((q+1)/2) := by
  rw [Fintype.card_zpowers,←lcm_cycleType,turn,Fin.cycleType_cycleRange (stopped hq)]
  simp [stop]
  omega

theorem advances (hq : 0 < q) (i : Fin (q+1))
    (le : i ≤ stop hq) : turn hq i ≠ i := by
  intro e
  have eq := congrArg Fin.val e
  rw [turn,Fin.coe_cycleRange_of_le le] at eq
  split at eq
  · rename_i he
    rw [he] at eq
    exact stopped hq (Fin.ext eq.symm)
  · omega

theorem reaches (hq : 0 < q) (i : Fin q) :
    ∃ g, dial hq g 0 = i.castSucc := by
  have small : i.castSucc ≤ stop hq := by
    change i.val ≤ 2*((q+1)/2)-1
    omega
  obtain ⟨x,_,see⟩ := Fin.isCycle_cycleRange (stopped hq)
  have p : (turn hq).SameCycle 0 i.castSucc :=
    (see (advances hq 0 (Fin.zero_le _))).symm.trans (see (advances hq _ small))
  obtain ⟨n,e⟩ := p
  exact ⟨⟨(turn hq)^n,Subgroup.zpow_mem_zpowers _ _⟩,e⟩

theorem resolves (hq : 0 < q) : Resolves (dial hq) := by
  intro p r e
  apply row_injective
  funext i
  obtain ⟨g,hg⟩ := reaches hq i
  exact (congrArg p hg.symm).trans ((e g).trans (congrArg r hg))

theorem odd (hq : 0 < q) : OddStep (dial hq) := by
  refine ⟨⟨turn hq,Subgroup.mem_zpowers _⟩,?_⟩
  change sign (Fin.cycleRange (stop hq)) = -1
  rw [Fin.sign_cycleRange]
  have e : (stop hq).val = 2*((q+1)/2-1)+1 := by
    dsimp only [stop]
    omega
  rw [e,pow_succ,pow_mul]
  simp

theorem cyclic (hq : 0 < q) :
    ∃ f : Stone q → Positions hq → List (Positions hq) → Fin (q+1),
    2 * Fintype.card (Stone q) = (q+1).factorial ∧
    Fintype.card (Positions hq) = 2*((q+1)/2) ∧
    ExactMenu f Replies ∧ Fail f 1 ∧ Pass q f 1 ∧
    Six (installation (Stone q) (1 : Positions hq)) (Admit (plus f)) ∧
    (∀ i w, Elected (installation (Stone q) (1 : Positions hq)) (Admit (plus f)) i w ↔ i = none) ∧
    ∀ c : Fin (q+1) → Fin q, ExactMenu (glass f c) Replies ∧
      Six (installation (Stone q) (1 : Positions hq)) (Admit (plus (glass f c))) ∧
      ∀ i w, Elected (installation (Stone q) (1 : Positions hq))
          (Admit (plus (glass f c))) i w ↔ i = none := by
  let k := dial hq
  exact ⟨full k,price hq,length hq,raw_menu k,lost k (resolves hq) (odd hq),found k,
    (conditions _ _).1,(conditions _ _).2,fun c => ⟨menu k c,conditions _ _⟩⟩

end Dial
end Trays

#print axioms Trays.Dial.stopped
#print axioms Trays.Dial.length
#print axioms Trays.Dial.advances
#print axioms Trays.Dial.reaches
#print axioms Trays.Dial.resolves
#print axioms Trays.Dial.odd
#print axioms Trays.Dial.cyclic
