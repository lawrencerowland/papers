import Question
import Clockwork

/-! From a numerical clock to three actual neighbouring sites.
The two initial partial hits may be fictitious. -/
namespace Eighteen
open Classical
noncomputable section

variable {f g : Toss → Bool} {w v : Word} {a b c : Toss} {s t : Clock}

theorem Three.weaken (u : Three f w) (e : ∀ x, f x = true → g x = true) :
    Three g w := by
  obtain ⟨p,i,j,k,q,d,r,l,h⟩ := u
  exact ⟨p,i,j,k,q,d,e i r,e j l,e k h⟩

theorem Three.cons (h : Three f w) (a : Toss) : Three f (a::w) := by
  obtain ⟨p,i,j,k,q,rfl,y⟩ := h
  exact ⟨a::p,i,j,k,q,rfl,y⟩

theorem Three.append (h : Three f w) (v : Word) : Three f (w++v) := by
  obtain ⟨p,i,j,k,q,rfl,y⟩ := h
  exact ⟨p,i,j,k,q++v,by simp,y⟩

theorem three_cons : Three f (a::b::c::w) ↔
    (f a = true ∧ f b = true ∧ f c = true) ∨ Three f (b::c::w) := by
  constructor
  · rintro ⟨_|⟨i,u⟩,x,y,z,v,e,k⟩
    · simp at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact Or.inl k
    · exact Or.inr ⟨u,x,y,z,v,(List.cons.inj e).2,k⟩
  · rintro (p|p)
    · exact ⟨[],a,b,c,w,rfl,p⟩
    · exact p.cons _

theorem three_length (h : Three f w) : 3 ≤ w.length := by
  obtain ⟨p,i,j,k,q,rfl,_⟩ := h
  simp;omega

def run (f : Toss → Bool) (s : Clock) : Word → Clock
  | [] => s
  | x::w => advance (run f s w) (f x)

theorem run_append (f : Toss → Bool) (s : Clock) (w v : Word) :
    run f s (w++v) = run f (run f s v) w := by
  induction w with
  | nil => rfl
  | cons x w ih => change advance (run f s (w++v)) (f x) = _;rw [ih];rfl

theorem tail_bound (p : s.tail ≤ 2) (e : Bool) : (advance s e).tail ≤ 2 := by
  unfold advance
  split_ifs <;> simp [reset]
  omega

theorem run_tail (p : s.tail ≤ 2) (f : Toss → Bool) (w : Word) :
    (run f s w).tail ≤ 2 := by
  induction w with
  | nil => exact p
  | cons _ _ ih => exact tail_bound ih _

theorem two (p : s.tail ≤ 2) (b c : Bool) :
    (advance (advance s c) b).tail = 2 ↔ b = true ∧ c = true := by
  have h : s.tail = 0 ∨ s.tail = 1 ∨ s.tail = 2 := by omega
  rcases h with h|h|h <;> cases b <;> cases c <;> simp [advance,h,reset]

theorem clock_test (p : s.tail ≤ 2) (f : Toss → Bool) (w : Word) :
    Three f w ↔ (run f s w).age + 2 < w.length := by
  induction w with
  | nil => exact iff_of_false (fun h => by simpa using three_length h) (by simp)
  | cons a w ih =>
    rcases w with _|⟨b,_|⟨c,w⟩⟩
    · exact iff_of_false (fun h => by simpa using three_length h) (by simp)
    · exact iff_of_false (fun h => by simpa using three_length h) (by simp)
    have h : (run f s (b::c::w)).tail = 2 ↔ f b = true ∧ f c = true :=
      two (run_tail p f w) _ _
    rw [three_cons,ih,← h,show run f s (a::b::c::w) = advance (run f s (b::c::w)) (f a) from rfl]
    cases f a <;> by_cases k : (run f s (b::c::w)).tail = 2 <;>
      simp [advance,k,reset]

end
end Eighteen
