import LensView
/-! Every aligned parent supplies the required child at arbitrary finite precision. The choice of child cancels the two external shifts. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

theorem cancel (f : Hue) (d : i < k) : (pad (take k (-f)) + f) i = 0 := by
  have h : take k (pad (take k (-f)) + f) = take k 0 := by rw [map_add,take_pad,←map_add,add_left_neg]
  exact (sees _).mp h i d

theorem copy (x : Reel) (s : aligned x a (k+1) u f g) (v : Tag) :
    ∃ j, 0 < j ∧ j < last k ∧ ∀ i < p k, readAt k (x (a+p k*j+i)) = readAt k (reel v i) := by
  let l : Listing k := (front k v,take (k+1) (-f),take k (-g))
  obtain ⟨j,q,b,r⟩ := offers l
  refine ⟨j,by omega,b,fun i m => ?_⟩
  have y : submask f k j = f := by funext n;simp [submask,show j ≠ 0 by omega]
  rw [within x s b.le m,r u,y,framed,early v m]
  change readAt k (turn ((pad (take (k+1) (-f))+f) (place k i))
    (pad (take k (-g))+g) (block k (fill (front k v)) i)) = _
  rw [cancel f (Nat.lt_succ_of_le (place_le m)),read_turn,map_add,take_pad,← map_add,
    add_left_neg,map_zero,add_zero,add_zero]
  exact alike (base (front k v)) i

theorem repeats (u v : Tag) (k : ℕ) :
    Often (fun t => 0 < t ∧ p k ∣ t ∧
      ∀ i < p k, readAt k (reel u (t+i)) = readAt k (reel v i)) := by
  let P := p (k+1)
  have w : 0 < P := pos _
  refine ⟨P+P,fun n => ?_⟩
  let a := P*(n/P)+P
  have h : P*(n/P)+n%P=n := Nat.div_add_mod _ _
  have z := Nat.mod_lt n w
  have d : p (k+1) ∣ a := dvd_add (Nat.dvd_mul_right _ _) (dvd_refl _)
  obtain ⟨u',f,g,s⟩ := grid u d
  obtain ⟨j,_,b,q⟩ := copy _ s v
  have t : p k*j + p k ≤ P := room b.le
  have m : n < a ∧ a ≤ n+P := by dsimp [a];omega
  have y : n < a+p k*j := m.1.trans_le (Nat.le_add_right _ _)
  refine ⟨a+p k*j,y.le,by omega,lt_of_le_of_lt (Nat.zero_le _) y,?_,q⟩
  exact dvd_add (dvd_trans (divides (Nat.le_succ _)) d) (Nat.dvd_mul_right _ _)

theorem read_reel_cont (n i : ℕ) : Continuous (fun u => readAt n (reel u i)) := by
  let k := n+i
  have a : i < p k := (Nat.le_add_left _ _).trans_lt (grows _)
  have e : (fun u => readAt n (reel u i)) =
      (fun v : Short k => readAt n (reel (fill v) i)) ∘ front k :=
    funext fun u => alike_reel (base (front k u)).symm (Nat.le_add_right _ _) a
  rw [e]
  exact continuous_of_discreteTopology.comp (front_cont _)

theorem reel_cont : Continuous reel := by
  refine continuous_pi fun i => ?_
  have w := read_reel_cont 1 i
  have c : Continuous (fun u : Tag => (reel u i).2.2) := by
    refine continuous_pi fun n => ?_
    exact (continuous_apply (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1))).comp (read_reel_cont (n+1) i).snd.snd
  exact w.fst.prod_mk (w.snd.fst.prod_mk c)

end
end Lens

#print axioms Lens.cancel
#print axioms Lens.copy
#print axioms Lens.repeats
#print axioms Lens.read_reel_cont
#print axioms Lens.reel_cont
