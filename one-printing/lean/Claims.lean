import Classification
import Variables

open Set Function
namespace Return.Circles
open Track Rates Ordering Exchange Geometry Placement Algebra Collections

variable {i j k n r m b w : ℕ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N T : Script} {Q R : Fact} {L : Menu}
variable {D E : Data} {K : Mask} {α : Type} {A : α → Menu}
variable (d : ∀ i, 0 < B i) (g : grows B) (a : ∃ t, ∀ i, R0 i ≤ t) (l : net B K)

example : universal B ↔ grows B := -- TEST universal
  universal_iff d

example : full_range B R0 ↔ grows B ∧ ∃ t, ∀ i, R0 i ≤ t := -- TEST inspection
  decks_iff d

example (p : respects B M) :
    Generated B M U (liftIndex B (germ Q)) ↔ visible M U Q := -- TEST lift
  lifts_iff d p

example : available B C R0 ↔ conditions B C R0 := -- TEST budget
  swaps_iff d

example (h : cyclic B K) :
    thin K ↔ ∀ M N, respects B M → respects B N → unchanged K M N → visible M = visible N := -- TEST stable
  stability_iff h

example : families Unit B C R0 K ↔ conditions B C R0 ∧ net B K := -- TEST location
  one_exact d

example [Nonempty α] : families α B C R0 K ↔ feasible α B C R0 K := -- TEST supply
  exact d

example : offered B C R0 K A ↔ suitable B C A := -- TEST criterion
  classification d g a l

example : near B C A ↔ offered B C R0 K A := -- TEST normal
  norm d g a l

example (t : sparse B C) (z : grows C) :
    offered B C R0 K A ↔ (∀ y, Rules (A y)) ∧ (unionFacts A).Countable := -- TEST sparse
  sparse_result d g a l t z

example : (∀ D : Bool → Menu, (∀ y, Rules (D y)) → offered B C R0 K D) ↔ grows C := -- TEST pairs
  absolute d g a l

example [Countable α] (z : grows C) (h : ∀ y, Rules (A y)) :
    offered B C R0 K A := -- TEST list
  any_list d g a l z h

open Inspection

example (h : ∀ i m w, trace M i m w → trace N i m w)
    (a : respects B M) (b : respects B N) : visible M = visible N := -- TEST walk
  all_walks d a b h

example (e : covered M N univ) (p : covered N M univ) :
    visible M = visible N := -- TEST transfer
  all_observers e p

end Return.Circles
