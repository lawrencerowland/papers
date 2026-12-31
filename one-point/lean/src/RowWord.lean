import RowMenu
/-! A row gives an infinite word by concatenating two copies with the second begun after an instruction. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {g h : Hue} {y z : RowLabel} {F G : RowLabel → RowLabel}
variable {s v w : Dressed} {A B : Dressed → Dressed} {d : ℕ}

abbrev RowWord := ℕ → Dressed

def tiles : ℕ → ℕ → Dressed → Dressed
  | 0,_ => id
  | n+1,t => if t < 2^n then tiles n t else tiles n (t-2^n) ∘ instr n

theorem more_tiles (e : t < 2^n) (u : n ≤ m) : tiles m t = tiles n t := by
  induction m, u using Nat.le_induction with
  | base => rfl
  | succ p v ih =>
    rw [tiles,if_pos (e.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) v)),ih]

theorem tiles_zero (n : ℕ) : tiles n 0 = id :=
  more_tiles (n:=0) (by decide) (Nat.zero_le n)

def printed (A : Dressed → Dressed) :=
  ∃ F : RowLabel → RowLabel, ∃ d > 0, Motion F ∧ sends F ∧
    ∀ v : Dressed, A v = printBadge d (F v.1)

theorem printed_order (q : FullOrder) : printed (playRow q) :=
  ⟨_,_,Nat.succ_pos q.1,(execute_ok q.2).1,(execute_ok q.2).2,fun _ => rfl⟩

theorem printed_comp (a : printed A ∨ A = id) (b : printed B) : printed (A ∘ B) := by
  rcases a with ⟨F,d,h,f,_,u⟩ | rfl
  · obtain ⟨G,k,_,g,e,v⟩ := b
    exact ⟨_,_,h,f.comp g,f.extends e,fun z => by rw [comp_apply,u,v];rfl⟩
  · exact b

theorem ground (a : printed A ∨ A = id) :
    ∃ F, Motion F ∧ (sends F ∨ F = id) ∧ ∀ v : Dressed, (A v).1 = F v.1 := by
  rcases a with ⟨F,d,_,f,b,u⟩ | rfl
  · exact ⟨_,f,Or.inl b,fun v => by rw [u];rfl⟩
  · exact ⟨_,motion_id,Or.inr rfl,fun _ => rfl⟩

theorem tiles_work (n t : ℕ) :
    printed (tiles n t) ∨ tiles n t = id := by
  induction n generalizing t with
  | zero => exact Or.inr rfl
  | succ n ih =>
    rw [tiles]
    split
    · exact ih _
    · exact Or.inl (printed_comp (ih _) (printed_order _))

theorem tiles_positive (n : ℕ) (v : 0 < t) (u : t < 2^n) : printed (tiles n t) := by
  induction n with
  | zero => rw [pow_zero] at u;omega
  | succ n ih =>
    rw [tiles]
    split
    · next e => exact ih e
    · exact printed_comp (tiles_work _ _) (printed_order _)

theorem tiles_cont (n t : ℕ) : Continuous (tiles n t) := by
  induction n generalizing t with
  | zero => exact continuous_id
  | succ n ih =>
    rw [tiles]
    split
    · exact ih _
    · exact (ih _).comp (play_cont _)

def sequenceOf (y : Dressed) : RowWord := fun i => tiles i i y

theorem seq_short (y : Dressed) (e : t < 2^n) : sequenceOf y t = tiles n t y := by
  rcases le_total n t with w|w
  · exact congrFun (more_tiles e w) _
  · exact congrFun (more_tiles (Nat.lt_two_pow t) w).symm _

theorem seq_zero (y : Dressed) : sequenceOf y 0 = y := rfl

theorem seq_cont : Continuous sequenceOf :=
  continuous_pi fun i => tiles_cont i i

theorem seq_after (y : Dressed) (e : i < 2^k) :
    sequenceOf y (2^k + i) = sequenceOf (instr k y) i := by
  rw [seq_short _ (n:=k+1) (by rw [pow_succ];omega),tiles,if_neg (by omega),
    Nat.add_sub_cancel_left,Function.comp_apply,seq_short _ e]

theorem seq_merge (i k : ℕ) :
    ∃ t > 0, ∀ b < k, sequenceOf (bare seedLabel) (t+b) = sequenceOf (bare (pin i)) (t+b) := by
  obtain ⟨a,b,d⟩ := do_later (0,.inl i) k
  refine ⟨2^a,pow_pos (by decide) _,fun j e => ?_⟩
  have u := (e.trans_le b).trans (Nat.lt_two_pow a)
  rw [seq_after _ u,seq_after _ u,d]
  exact congrArg (fun y => sequenceOf (printBadge 1 y) j) (strike_pin i)
end
end Lens

#print axioms Lens.more_tiles
#print axioms Lens.tiles_zero
#print axioms Lens.printed_order
#print axioms Lens.printed_comp
#print axioms Lens.ground
#print axioms Lens.tiles_work
#print axioms Lens.tiles_positive
#print axioms Lens.tiles_cont
#print axioms Lens.seq_short
#print axioms Lens.seq_zero
#print axioms Lens.seq_cont
#print axioms Lens.seq_after
#print axioms Lens.seq_merge
