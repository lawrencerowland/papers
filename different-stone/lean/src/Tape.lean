import Finitary
import Comparison

/- Countably many two-way strips. Every label appears once.
   A single swap works simultaneously across all addresses.
   The raw equality relation between any two readings is preserved. -/
open TheoremIV Bearer Finset Equiv
open scoped Classical
namespace Trays
namespace Tape
open Instruments FiniteReaders Labels

def distance : List Bool → ℤ
  | [] => 0
  | true :: xs => 1 + distance xs
  | false :: xs => -1 + distance xs

theorem walks (l m : List Bool) : distance (l ++ m) = distance l + distance m := by
  induction l with
  | nil => simp [distance]
  | cons a l ih => cases a <;> simp [distance,ih,add_assoc]

theorem right (n : ℕ) : distance (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,distance,ih]; omega

theorem left (n : ℕ) : distance (List.replicate n false) = -(n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,distance,ih]; omega

theorem reach (d : ℤ) : ∃ l : List Bool, distance l = d := by
  by_cases h : 0 ≤ d
  · exact ⟨_,(right d.toNat).trans (Int.toNat_of_nonneg h)⟩
  exact ⟨_,(left (-d).toNat).trans (by rw [Int.toNat_of_nonneg (by omega),neg_neg])⟩

def raw (p : Stone) (j : ℤ) (l : List Bool) : ℤ :=
  p.val.1 (p.val.2 + j + distance l)

def drive : Device (Perm ℤ × ℤ) Bool ℤ :=
  ⟨fun x => x.1 x.2, fun x b => (x.1,x.2 + if b then 1 else -1)⟩

theorem advance (s : Perm ℤ) (k : ℤ) (l : List Bool) :
    Run drive (s,k) l = (s,k + distance l) := by
  induction l generalizing k with
  | nil => simp [Run,distance]
  | cons b l ih =>
    cases b <;> simp [Run,drive,distance] <;> change Run drive _ l = _ <;>
      rw [ih,add_assoc]

theorem realisation (p : Stone) (j : ℤ) :
    Response drive (p.val.1,p.val.2+j) = raw p j := by
  funext l
  rw [Response,advance]
  rfl

theorem onto (p : Stone) (j : ℤ) : Function.Surjective (raw p j) := by
  intro x
  obtain ⟨t,h⟩ := p.val.1.surjective x
  obtain ⟨l,hl⟩ := reach (t-(p.val.2+j))
  exact ⟨l,by simp [raw,hl,h]⟩

theorem change {K : Type} (c : ℤ → K) (p : Stone) (j : ℤ) (l : List Bool) :
    After (glass raw c p j) l = glass raw c p (j + distance l) := by
  funext m
  simp [glass,raw,After,walks,add_assoc]

theorem menu {K : Type} (c : ℤ → K) : ExactMenu (glass raw c) Replies := by
  intro p j r
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨l,h⟩ := reach (k-j)
    refine ⟨l,?_⟩
    rw [change,h,show j+(k-j)=k by omega]
  rintro ⟨l,rfl⟩
  exact ⟨_,(change c p j l).symm⟩

theorem exact_menu : ExactMenu raw Replies := menu id

theorem same_raw {p r : Stone} {j k : ℤ} (e : raw p j = raw r k) :
    p.val.2 + j = r.val.2 + k ∧ p.val.1 = r.val.1 := by
  have move (d : ℤ) : p.val.1 (p.val.2+j+d) = r.val.1 (r.val.2+k+d) := by
    obtain ⟨l,rfl⟩ := reach d
    exact congrFun e l
  obtain ⟨S,h,_⟩ := p.property
  obtain ⟨T,g,_⟩ := r.property
  obtain ⟨x,hx⟩ := Infinite.exists_not_mem_finset (S ∪ T)
  have a : p.val.1 x = x := by
    by_contra ne
    exact hx (mem_union_left _ (h x ne))
  have b : r.val.1 x = x := by
    by_contra ne
    exact hx (mem_union_right _ (g x ne))
  have eq := move (x-(p.val.2+j))
  rw [add_sub_cancel,a] at eq
  have := r.val.1.injective (b.trans eq)
  have off : p.val.2 + j = r.val.2 + k := by omega
  refine ⟨off,Perm.ext ?_⟩
  intro y
  have u := move (y-(p.val.2+j))
  rwa [←off,add_sub_cancel] at u

theorem lost (here : ℤ) : Fail raw here := by
  intro p j h
  obtain ⟨r,e⟩ := (recurs_iff ..).mp h (j+1)
  obtain ⟨off,same⟩ := same_raw e
  have g := r.property
  rw [same] at g
  have := same_parity g p.property
  omega

def perm (a b j k : ℤ) : Perm ℤ :=
  if j%2 = k%2 then 1 else swap a b

theorem perm_mul (a b j k t : ℤ) :
    perm a b k t * perm a b j k = perm a b j t := by
  unfold perm
  split_ifs <;> first | omega | simp

def reassign {a b : ℤ} (n : a ≠ b) (j k : ℤ) (p : Stone) : Stone :=
  ⟨(perm a b j k * p.val.1,p.val.2+j-k),by
    dsimp only [perm]
    split
    · rw [one_mul]
      exact Labels.same p.property (by omega)
    exact odd_swap p.property n (by omega)⟩

variable {a b : ℤ}

theorem back (n : a ≠ b) (j k : ℤ) (p : Stone) :
    reassign n k j (reassign n j k p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · dsimp only [reassign]
    rw [←mul_assoc,perm_mul]
    simp [perm]
  dsimp [reassign]
  omega

theorem coherent (n : a ≠ b) (j k t : ℤ) (p : Stone) :
    reassign n k t (reassign n j k p) = reassign n j t p := by
  apply Subtype.ext
  apply Prod.ext
  · dsimp only [reassign]
    rw [←mul_assoc,perm_mul]
  dsimp [reassign]
  omega

def bijection (n : a ≠ b) (j k : ℤ) : Stone ≃ Stone :=
  ⟨reassign n j k,reassign n k j,back n j k,back n k j⟩

theorem positions (n : a ≠ b) (j k : ℤ) (p : Stone) (l : List Bool) :
    raw (bijection n j k p) k l = perm a b j k (raw p j l) := by
  change (perm a b j k * p.val.1) (p.val.2+j-k+k+distance l) = _
  rw [sub_add_cancel]
  rfl

theorem cross (n : a ≠ b) (j k : ℤ) (p r : Stone) (l m : List Bool) :
    raw (bijection n j k p) k l = raw (bijection n j k r) k m ↔
    raw p j l = raw r j m := by rw [positions,positions,Equiv.apply_eq_iff_eq]

theorem matched {K : Type} [Fintype K] (c : ℤ → K) :
    ∃ a b : ℤ, ∃ n : a ≠ b, ∀ j k p, glass raw c (bijection n j k p) k = glass raw c p j := by
  obtain ⟨x,y,d,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun u : Fin (Fintype.card K+1) => c u.val) (by simp)
  have ne : (x.val : ℤ) ≠ y.val := by
    intro h
    exact d (Fin.ext (Int.ofNat_inj.mp h))
  refine ⟨_,_,ne,?_⟩
  intro j k p
  funext l
  change c (raw _ k l) = c (raw p j l)
  rw [positions]
  unfold perm
  split
  · rfl
  simp only [swap_apply_def]
  split_ifs with u v
  · rw [u]; exact e.symm
  · rw [v]; exact e
  rfl

theorem found (here : ℤ) : Passes raw here := by
  intro K t c p j
  letI := t
  apply (recurs_iff ..).mpr
  intro k
  obtain ⟨a,b,n,h⟩ := matched c
  exact ⟨_,h j k p⟩

theorem breaker :
    ∃ R : ℤ → ℤ → Prop, Symmetric R ∧ ∀ j p r,
      ¬(∀ x y, R (raw r (j+1) x) (raw r (j+1) y) ↔ R (raw p j x) (raw p j y)) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α:=ℤ) (β:=ℕ)
  obtain ⟨R,s,h⟩ := Comparison.prior (X:=List Bool) e
  refine ⟨R,s,?_⟩
  intro j p r b
  obtain ⟨off,same⟩ := same_raw (h _ _ (onto p j) b)
  have g := r.property
  rw [same] at g
  have := same_parity g p.property
  omega

/-- Two buttons, countably many addresses and countably many settings.
    Even finite conjunctions and negation may be admitted.
    Each separate finite reader permits an actual matching bijection.
    In the combined language there is no admitted essence of an ordinary
    occurrence. With raw equality every ordinary occurrence fails. -/
theorem example_full (here : ℤ) :
    ExactMenu raw Replies ∧
    (∀ (K : Type) (_ : Fintype K) (c : ℤ → K), ExactMenu (glass raw c) Replies) ∧
    Passes raw here ∧ Fail raw here ∧
    Complements (Allowed raw) ∧ Meetings (Allowed raw) ∧
    Six (installation Stone here) (Allowed raw) ∧
    Six (installation Stone here) (Admit (plus raw)) ∧
    (∀ p j, Elected (installation Stone here) (Allowed raw) p j ↔ p = none) ∧
    (∀ p j, Elected (installation Stone here) (Admit (plus raw)) p j ↔ p = none) ∧
    ∀ i j, Scott (installation Stone here) (Allowed raw) (some i) j ∧
      ¬HasEssence (installation Stone here) (Allowed raw) (some i) j :=
  ⟨exact_menu,fun _ _ => menu,found here,lost here,neg raw,meet raw,(FiniteReaders.vote (found here)).1,
    (conditions raw here).1,(FiniteReaders.vote (found here)).2,(conditions raw here).2,
    fun i j => ⟨all_pass (found here) _ _,no_essences (found here) (lost here) i j⟩⟩

end Tape
end Trays

#print axioms Trays.Tape.walks
#print axioms Trays.Tape.right
#print axioms Trays.Tape.left
#print axioms Trays.Tape.reach
#print axioms Trays.Tape.advance
#print axioms Trays.Tape.realisation
#print axioms Trays.Tape.onto
#print axioms Trays.Tape.change
#print axioms Trays.Tape.menu
#print axioms Trays.Tape.exact_menu
#print axioms Trays.Tape.same_raw
#print axioms Trays.Tape.lost
#print axioms Trays.Tape.perm_mul
#print axioms Trays.Tape.back
#print axioms Trays.Tape.coherent
#print axioms Trays.Tape.positions
#print axioms Trays.Tape.cross
#print axioms Trays.Tape.matched
#print axioms Trays.Tape.found
#print axioms Trays.Tape.breaker
#print axioms Trays.Tape.example_full
