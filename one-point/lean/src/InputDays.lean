import EntireFibre
/-! Each edge check can be confined to permitted days supplied in advance. The pauses add only whole cycles of the common list. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}

def longRuns (H : Dates) := ∀ m : ℕ, ∃ a, ∀ i < m, a+i ∈ H

def roomFor (H : Shade → Dates) := ∀ V, IsClopen V → longRuns (H V)

variable {H : Shade → Dates}

theorem put {U' : Dates} (d : longRuns U') (k m : ℕ) (w : 0 < m) :
    ∃ a, ∀ i < m, m * (4 + size k * (a+1)) + i ∈ U' := by
  let b := m*size k
  have v : 0 < b := Nat.mul_pos w (size_pos k)
  obtain ⟨n,g⟩ := d (m*4+b+m)
  refine ⟨n / b,fun i h => ?_⟩
  have u := Nat.mod_lt n v
  have t := Nat.div_add_mod n b
  have e : m * (4 + size k * (n / b+1)) + i = n + (m*4 + b - n%b + i) := by
    rw [Nat.mul_add,Nat.mul_succ (size k) (n/b),Nat.mul_add m (size k * (n/b)),←Nat.mul_assoc]
    change m*4+(b*(n/b)+b)+i = _
    omega
  rw [e]
  apply g
  omega

variable [Layout]

def placed (H : Shade → Dates) := ∀ k, ∀ i < p k, whenCheck k+i ∈ H (ask (issue k))

theorem layout_choice (d : roomFor H) : ∃ τ : Layout, @placed τ H := by
  have w (k m : ℕ) : ∃ a, ∀ i < m, m * (4 + size k * (a+1)) + i ∈ H (ask (issue k)) := by
    by_cases g : 0 < m
    · exact put (d _ (clopen _)) k m g
    · exact ⟨0,fun i h => by omega⟩
  choose f e using w
  exact ⟨⟨f⟩,fun k => e k _⟩

theorem on_day (t : ℕ) (A : Bank) : display (step^[t] (start A)) = (reel (dark A) t).2.2 :=
  colour _ _

def usedEdge (H : Shade → Dates) := ∀ t, ∃ i a b, ∀ A B : Bank,
  (t ∈ H (ask i) → A i a b = B i a b) →
  display (step^[t] (start A)) = display (step^[t] (start B))

theorem local_input (d : placed H) : usedEdge H := by
  intro t
  by_cases h : 0 < t
  · obtain ⟨k,_,_,_,y,l|l|l|⟨⟨i,b,w⟩,l⟩⟩ := date (m:=0) h
    · exact ⟨0,0,0,fun A B _ => by rw [on_day,on_day,l,l]⟩
    · exact ⟨0,0,0,fun A B _ => by rw [on_day,on_day,l,l,check_dark,check_dark]⟩
    · exact ⟨0,0,0,fun A B _ => by rw [on_day,on_day,l,l,request_dark,request_dark]⟩
    · refine ⟨issue k,row k,column k,fun A B p' => ?_⟩
      have v := p' (w.symm ▸ d k i b)
      simp only [on_day,l,dark,turn,probe,address,v]
  · have e : t=0 := by omega
    exact ⟨0,0,0,fun A B _ => by rw [on_day,on_day,e,at_zero,at_zero];rfl⟩

end
end Lens

#print axioms Lens.put
#print axioms Lens.layout_choice
#print axioms Lens.on_day
#print axioms Lens.local_input
