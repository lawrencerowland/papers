import Addresses

/-! Choosing finite lengths and placing a requested labelled block
alongside a prescribed finite list of signal returns. -/
namespace Blue
noncomputable section
open Label
namespace Scale
variable (D : Scale) {Z : PairSeq} {k t r q a b x : ℕ}

def Ample (D : Scale) (Z : PairSeq) :=
  ∀ k (s : Word) (a : ℕ), ∃ r, a ≤ r ∧ r < a+D.run k ∧
    D.p k ∣ r ∧ Same Z s (k+1) (D.p k) r

theorem ample_exists (g : Guards Z) : ∃ D : Scale, D.Ample Z := by
  have e : ∀ k d : ℕ, ∃ h, 0 < h ∧ (0 < d → ∀ (s : Word) (a : ℕ),
      ∃ r, a ≤ r ∧ r < a+h ∧ d ∣ r ∧ Same Z s (k+1) d r) := by
    intro k d
    by_cases w : 0 < d
    · obtain ⟨h,p⟩ := g.good (k+1) d d w
      refine ⟨h+1,by omega,fun _ s a => ?_⟩
      obtain ⟨r,l,u,v⟩ := p s a
      exact ⟨r,l,by omega,v⟩
    · exact ⟨1,by decide,fun u => (w u).elim⟩
  choose h l using e
  let p : ℕ → ℕ := Nat.rec 2 (fun k d => d*(2 + size k*h k d))
  let D : Scale := ⟨p,fun k => h k (p k),rfl,fun k => (l k _).1,fun _ => rfl⟩
  exact ⟨D,fun k => (l k (p k)).2 (D.positive k)⟩

theorem fit (h : q < D.many k) : q*D.p k < D.p (k+1) := by
  rw [D.next,Nat.mul_comm (D.p k)]
  exact Nat.mul_lt_mul_of_pos_right h (D.positive k)

theorem slot (s : Word) (w : D.p (k+1) ∣ t) (l : 0 < q) (h : q < D.many k) :
    D.level k (t+q*D.p k) ∧
    D.loc s k (t+q*D.p k) = child k (D.run k) q (D.loc s (k+1) t) := by
  have e := D.fit h
  have b := Nat.dvd_trans (D.divides (Nat.le_succ k)) w
  refine ⟨⟨Nat.dvd_add b (Nat.dvd_mul_left _ _),?_⟩,?_⟩
  · intro d
    exact (not_le_of_gt e) (Nat.le_of_dvd (Nat.mul_pos l (D.positive k))
      ((Nat.dvd_add_right w).mp d))
  · rw [D.read s k _,D.inside s w e le_rfl,D.digit_shift w,D.step_digit e,
      Nat.mul_div_cancel _ (D.positive k)]

theorem reach_inside (v : Ample D Z) (s e : Word) (z : Label) (w : D.p (k+1) ∣ t) :
    ∃ r, t < r ∧ r < t + D.p (k+1) ∧ D.level k r ∧
      Match k (D.loc s k r) z ∧ Same Z e (k+1) (D.p k) r := by
  obtain ⟨a,f,p⟩ := reach k (D.loc s (k+1) t).flag z
  let q := 2 + a*D.run k
  let b := t+q*D.p k
  obtain ⟨r,l,h,d,u⟩ := v k e b
  have dv : D.p k ∣ b :=
    Nat.dvd_add (Nat.dvd_trans (D.divides (Nat.le_succ k)) w) (Nat.dvd_mul_left _ _)
  let j := (r-b) / D.p k
  have jm : j < D.run k := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : r-b < _)
  have rq : r = t + (q+j)*D.p k := by
    rw [Nat.add_mul,← Nat.add_assoc]
    change r = b + ((r-b) / D.p k)*D.p k
    rw [Nat.div_mul_cancel (Nat.dvd_sub l d dv)]
    omega
  have lo : 2 ≤ q+j := le_trans (Nat.le_add_right 2 (a*D.run k)) (Nat.le_add_right q j)
  have hi : q+j < D.many k := by
    have a' := Nat.mul_le_mul_right (D.run k) f
    rw [Nat.succ_mul] at a'
    dsimp only [q,many]
    omega
  have one := D.positive k
  have large : 0 < q+j := by omega
  have right := D.fit hi
  have left := Nat.mul_pos large one
  obtain ⟨r',t'⟩ := D.slot s w large hi
  refine ⟨r,by omega,by omega,rq.symm ▸ r',?_,u⟩
  have key : (q+j-2) / D.run k = a := by
    dsimp only [q]
    rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_comm (a*_),Nat.add_mul_div_right _ _ (D.pos k),Nat.div_eq_of_lt jm, Nat.zero_add]
  rw [rq,t',child,if_neg (by omega : q+j ≠ 0),if_neg (by omega : q+j ≠ 1),key]
  exact p

theorem next_multiple (k a : ℕ) : ∃ t, a ≤ t ∧ t ≤ a+D.p k ∧ D.p k ∣ t := by
  have h := Nat.mod_add_div a (D.p k)
  have l := Nat.mod_lt a (D.positive k)
  refine ⟨D.p k * (a / D.p k+1),?_,?_,Nat.dvd_mul_right _ _⟩ <;>
    rw [Nat.mul_add,Nat.mul_one] <;> omega

theorem supply (v : Ample D Z) (s : Word) (k : ℕ) :
    Often (fun r => D.level k r ∧ Match k (D.loc s k r) (root s) ∧
      Same Z s (k+1) (D.p k) r) := by
  refine ⟨2 * D.p (k+1),fun a => ?_⟩
  obtain ⟨t,l,h,d⟩ := D.next_multiple (k+1) a
  obtain ⟨r,l',h',p⟩ := D.reach_inside v s s (root s) d
  exact ⟨r,by omega,by omega,p⟩

theorem odd_supply (v : Ample D Z) (s : Word) (a : ℕ) :
    ∃ r, a ≤ r ∧ r ≤ a + 2*D.p 1 ∧ ¬2 ∣ r ∧ D.raw s r = true := by
  obtain ⟨t,l,h,d⟩ := D.next_multiple 1 a
  obtain ⟨r,l',h',p,m,_⟩ := D.reach_inside (k:=0) v s s (solid false) d
  change r < t+D.p 1 at h'
  have e := Nat.dvd_trans (D.even 0) p.1
  have o : ¬2 ∣ r+1 := fun y => (by decide : ¬(2 ∣ 1)) ((Nat.dvd_add_right e).mp y)
  refine ⟨r+1,by omega,by omega,o,?_⟩
  rw [raw,if_neg o,D.inside s p.1 (by rw [D.base];decide : 1 < D.p 0) le_rfl,m.1]
  rfl

end Scale
end
end Blue

#print axioms Blue.Scale.ample_exists
#print axioms Blue.Scale.fit
#print axioms Blue.Scale.slot
#print axioms Blue.Scale.reach_inside
#print axioms Blue.Scale.next_multiple
#print axioms Blue.Scale.supply
#print axioms Blue.Scale.odd_supply
