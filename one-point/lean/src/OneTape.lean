import TapeDays
import TapeColumns
import TapeThreshold
import OneForAll
/-! All three descriptive classifications in one fixed minimal binary subshift. Allowed dates can be given in advance. The simultaneous description controls the entire display and the actual bit there. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {k l i j a b r n m t : ℕ} {x y z : Hue} {s : Word} {A B : Bank} {V U : Set Hue}
variable {u v w : Tag} {f g h : Hue}
open MeasureTheory
variable {P : Type} [TopologicalSpace P] {q : P} {j₀ : P → Baire} {S : Set (P × Album)}
variable {C : ClosedInput} {o y₀ : Baire} {J : Set ℕ} {H : Album}
variable [Layout]
variable {K : Set State} {W : Dates} {D : Set Hue}
variable {F : ℕ → Set P} {E : Shade → Set P}

variable {H : Shade → Dates}

def directed (H : Shade → Dates) (P : Type) [TopologicalSpace P] :=
  ∃ F : (Shade → Set P) → P → Tape,
    (∀ E x, F E x ∈ board) ∧
    (∀ E, obeys E → columns E → Continuous (F E) ∧
      ∀ x V, IsClopen V → (Diary nextBit (F E x) (screened V) ∈ central ↔ x ∈ E V)) ∧
    (∀ t, ∃ V, IsClopen V ∧ ∀ E B x y, (t ∈ H V → E V = B V ∧ x = y) →
      (F E x).val t = (F B y).val t ∧
      screen (nextBit^[t] (F E x)) = screen (nextBit^[t] (F B y)))

theorem tape_programs (u : Continuous j₀) (v : Injective j₀) (d : planned H) :
    directed H P := by
  obtain ⟨T,q⟩ := book u v
  let g := fun (E : Shade → Set P) x i => T (E (ask i)) x
  refine ⟨fun E x => beginTape (g E x),fun _ _ => mem_range_self _,?_,?_⟩
  · intro E r h
    have w := fun i => q _ (h _ (clopen i))
    have a : Continuous (g E) := continuous_pi fun i => (w i).1
    exact ⟨begin_cont.comp a,fun x _ => tape_correct r x (A:=g E x) (fun i => (w i).2 x)⟩
  · intro n
    obtain ⟨i,a,b,w⟩ := one_edge d n
    refine ⟨ask i,clopen i,fun E B x y h => Prod.mk.inj (w (g E x) (g B y) fun e => ?_)⟩
    obtain ⟨q,rfl⟩ := h e
    simp only [g,q]

theorem tape_outside (h : planned H) (x y : Tape) (a : x ∈ board) (b : y ∈ board)
    (r : ∀ V, IsClopen V → t ∉ H V) :
    x.val t = y.val t ∧ screen (nextBit^[t] x) = screen (nextBit^[t] y) := by
  obtain ⟨A,rfl⟩ := a
  obtain ⟨B,rfl⟩ := b
  obtain ⟨i,_,_,p⟩ := one_edge h t
  exact Prod.mk.inj (p A B fun e => (r _ (clopen i) e).elim)

theorem tape_rule (h : planned H) :
    ruleFor nextBit torch screen board H tapeCalendar := by
  refine ⟨continuous_next,tape_minimal,torch_clopen,screen_cont,fun a _ => all_lit a,
    torch_day,range_nonempty _,isCompact_range begin_cont,on_board,
    fun x a y b _ r => (tape_outside h x y a b r).2,?_⟩
  intro P _ _ j a b
  obtain ⟨F,q,w,v⟩ := tape_programs a b h
  exact ⟨⟨F,q,w,fun t => by
    obtain ⟨V,l,r⟩ := v t
    exact ⟨V,l,fun E B x y p => (r E B x y p).2⟩⟩,fun _ => complete_tape a b⟩

def together (H : Shade → Dates) :=
  planned H ∧ Uniform baseTape ∧
  ruleFor nextBit torch screen board H tapeCalendar ∧
  sizeLaw nextBit torch screen board ∧
  paletteLaw nextBit torch screen board tapeCalendar ∧
  (∀ (P : Type) [TopologicalSpace P] (j : P → Baire), Continuous j → Injective j → directed H P) ∧
  (∃ f, fixedFamily f) ∧ (∃ f, choiceOffer f)

theorem integrated (h : planned H) : together H :=
  ⟨h,tape_uniform,tape_rule h,all_tape_sizes,tape_law,fun _ _ _ a b => tape_programs a b h,
    forecast_family,offers_exist⟩

theorem universal_tape (H : Shade → Dates) (q : roomFor H) :
    ∃ τ : Layout, @together τ H := by
  obtain ⟨τ,w⟩ := arrange q
  exact ⟨τ,@integrated τ H w⟩
end
end Lens

#print axioms Lens.tape_programs
#print axioms Lens.tape_outside
#print axioms Lens.tape_rule
#print axioms Lens.integrated
#print axioms Lens.universal_tape
