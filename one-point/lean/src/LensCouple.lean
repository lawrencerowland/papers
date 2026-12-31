import LensAligned
/-! One comparison colour suffices throughout an entire high aligned block. Checks matter only at ranks above the one used. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

theorem related (bb : B = A ∨ V = univ) (a₀ : z - request (lit A s z) l ∈ V) (e : z ∈ V) (b : 0 < j)
    (c : ∀ r ≤ k, check (lit A s z) l r = 0) :
    ∃ x ∈ V, (child l (dark B) j).1 = (child l (lit A s z) j).1 ∧
      (∀ r ≤ k, (child l (dark B) j).2.1 r = (child l (lit A s z) j).2.1 r) ∧
      (child l (dark B) j).2.2 = (child l (lit A s z) j).2.2 + (x-z) := by
  by_cases a : j=3
  · refine ⟨_,a₀,?_⟩
    rw [a]
    simp [child,request_dark]
  by_cases t : j = last l
  · let X := probe (dark B) l - probe (lit A s z) l + z
    have g : X ∈ V := by
      rcases bb with rfl|rfl
      · simpa only [X,probe_lit,sub_self,zero_add] using e
      · exact mem_univ _
    have d : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by have := beyond l;omega
    refine ⟨X,g,?_⟩
    simp only [child,if_neg d.1,if_neg d.2.1,if_neg d.2.2,if_neg a,if_pos t,X]
    exact ⟨trivial,fun _ _ => trivial,by abel⟩
  refine ⟨z,e,?_⟩
  by_cases d : j=2
  · subst j
    exact ⟨rfl,fun r t => by simp [child,check_dark,c _ t],by simp [child]⟩
  by_cases h : j = 1
  · simp [child,h]
  simp [child,b.ne',a,d,h,t]

theorem low_rank (d : p k ∣ a) (b : ¬p (k+1) ∣ a) (r : t < p k) : rank (a+t) ≤ k := by
  by_cases e : t=0
  · rw [e,Nat.add_zero];exact maximal b
  rw [rank_inside (Nat.pos_of_ne_zero e) r d]
  exact (rank_lt (Nat.pos_of_ne_zero e) r).le

theorem twin (bb : B = A ∨ V = univ) (a₀ : z - request (lit A s z) l ∈ V) (e : z ∈ V)
    (d : p k ∣ a) (b : ¬p (k+1) ∣ a) (h : p l ≤ a) (w : a < p (l+1)) (m : k ≤ l)
    (c : ∀ r ≤ k, check (lit A s z) l r = 0) :
    ∃ x ∈ V, ∀ t < p k,
      reel (dark B) (a+t) = turn 0 (x-z) (reel (lit A s z) (a+t)) := by
  let j := a/p l
  have y : 0 < j := Nat.div_pos h (pos l)
  have q : j ≤ last l := by
    rw [period,Nat.mul_comm] at w
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pos _)).mpr w)
  have h' : p k ∣ a%p l := by
    have u : p k ∣ p l*(a/p l)+a%p l := by rwa [Nat.div_add_mod]
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (divides m) _)).mp u
  have h'' := Nat.mod_lt a (pos l)
  have x := Nat.le_of_dvd (Nat.sub_pos_of_lt h'') (Nat.dvd_sub h''.le (divides m) h')
  obtain ⟨u,g,r,f,p'⟩ := related bb a₀ e y c
  refine ⟨u,g,fun t z' => ?_⟩
  have eq : a+t = p l*j+(a%p l+t) := by rw [←Nat.add_assoc,Nat.div_add_mod]
  have bound : a%p l+t < p l := by omega
  have z'' := low_rank d b z'
  rw [eq,slot_rank y q bound] at z''
  rw [eq,at_slot _ q bound,at_slot _ q bound,r,f _ z'',p',turn_twice,add_zero]

theorem eventually_twin (bb : B = A ∨ V = univ) (v : certified A s i) (e : z ∈ V) (k : ℕ)
    (a₀ : ∃ m, ∀ l ≥ m, z - request (lit A s z) l ∈ V) :
    ∃ N, ∀ a ≥ N, p k ∣ a → (¬p (k+1) ∣ a) →
      ∃ x ∈ V, ∀ t < p k,
      reel (dark B) (a+t) = turn 0 (x-z) (reel (lit A s z) (a+t)) := by
  obtain ⟨m,b⟩ := good_check (z:=z) v k
  obtain ⟨j,r⟩ := a₀
  refine ⟨p (k+m+j),fun a l d u => ?_⟩
  obtain ⟨n,h,q⟩ := bracket ((pos _).trans_le l)
  have w : k+m+j ≤ n := le_of_not_gt fun y => (q.trans_le (expands.monotone y)).not_le l
  exact twin bb (r _ (by omega)) e d u h q (by omega) (b n (by omega))

end
end Lens

#print axioms Lens.related
#print axioms Lens.low_rank
#print axioms Lens.twin
#print axioms Lens.eventually_twin
