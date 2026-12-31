import LensSlots
/-! Every aligned block is a level word with a mask and a uniform colour shift. No recognition of cuts from the visible track is assumed. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
variable [Layout]

def framed (u : Tag) (f g : Hue) (k i : ℕ) :=
  turn (f (place k i)) g (block k u i)

theorem descend (u : Tag) (f g : Hue) (v : j ≤ last k) (q : i < p k) :
    framed u f g (k+1) (p k*j+i) =
    framed (child k u j).1 ((child k u j).2.1 + submask f k j) ((child k u j).2.2+g) k i := by
  rw [framed,read _ _ q,turn_twice,inside_mask f v q]
  rfl

theorem inside (u : Tag) (g h : Hue) (s : k ≤ l) (d : p k ∣ a) (e : a < p l) :
    ∃ w f z, ∀ i < p k, framed u g h l (a+i) = framed w f z k i := by
  induction l,s using Nat.le_induction generalizing a u g h with
  | base =>
    have z : a=0 := by_contra fun f => e.not_le (Nat.le_of_dvd (Nat.pos_of_ne_zero f) d)
    exact ⟨u,g,h,fun i _ => by rw [z,Nat.zero_add]⟩
  | succ r v ih =>
    let P := p r
    have m : p k ∣ P := divides v
    have h' : p k ∣ a%P := by
      have w : p k ∣ P*(a/P)+a%P := by rwa [Nat.div_add_mod]
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left m _)).mp w
    have z : a%P < P := Nat.mod_lt _ (pos r)
    have y := Nat.le_of_dvd (Nat.sub_pos_of_lt z) (Nat.dvd_sub z.le m h')
    have j : a/P ≤ last r := by
      rw [period,Nat.mul_comm] at e
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pos r)).mpr e)
    let c := child r u (a/P)
    obtain ⟨w,f,q,b⟩ := ih c.1 (c.2.1+submask g r (a/P)) (c.2.2+h) h' z
    refine ⟨w,f,q,fun i t => ?_⟩
    have eq : a+i = p r*(a/P)+(a%P+i) := by rw [←Nat.add_assoc,Nat.div_add_mod]
    have m' : a%P+i < p r := by change a%P+i < P;omega
    rw [eq,descend _ _ _ j m']
    exact b i t

def aligned (x : Reel) (a k : ℕ) (u : Tag) (f g : Hue) :=
  ∀ i < p k, x (a+i) = framed u f g k i

theorem grid (u : Tag) (d : p k ∣ a) : ∃ v f g, aligned (reel u) a k v f g := by
  have p' : a + p k < p (a + p k + k) := by have := grows (a+p k+k);omega
  obtain ⟨v,f,g,w⟩ := inside u 0 0 (k:=k) (l:=a+p k+k) (by omega) d (by have := pos k;omega)
  refine ⟨v,f,g,fun i q => ?_⟩
  rw [early u (k:=a+p k+k) (by omega)]
  simpa only [framed,Pi.zero_apply,plain] using w i q

theorem within (x : Reel) (h : aligned x a (k+1) u f g) (b : j ≤ last k) (r : i < p k) :
    x (a+p k*j+i) =
      framed (child k u j).1 ((child k u j).2.1 + submask f k j) ((child k u j).2.2+g) k i := by
  rw [Nat.add_assoc,h _ (by have := room b;omega),descend _ _ _ b r]

end
end Lens

#print axioms Lens.descend
#print axioms Lens.inside
#print axioms Lens.grid
#print axioms Lens.within
