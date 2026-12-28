import Limits

/- The permitted swaps are disjoint neighbouring pairs, fixed
   before the data are given. One pair per full block suffices. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

def proper (b : ℕ) (s : Finset ℤ) :=
  (∀ t ∈ s, 0 ≤ t ∧ t+1 < (b:ℤ)) ∧ ∀ t ∈ s, ∀ u ∈ s, t < u → t+1 < u

def start (q x : ℤ) := q*x+(q-7+2*(clock x%2:ℕ))

def pairs (q : ℤ) (b : ℕ) : Finset ℤ :=
  (Finset.Ico 0 ((b:ℤ)/q)).image (start q)

theorem in_pairs (g : 7 ≤ q) :
    t ∈ pairs q b ↔ ∃ x, 0 ≤ x ∧ q*(x+1) ≤ (b:ℤ) ∧ start q x = t := by
  simp only [pairs,Finset.mem_image,Finset.mem_Ico]
  have w : ∀ x : ℤ, x < (b:ℤ)/q ↔ q*(x+1) ≤ (b:ℤ) := by
    intro x
    rw [mul_comm,(Int.le_ediv_iff_mul_le (by omega : 0 < q)).symm]
    omega
  simp only [w,and_assoc]

theorem adjacent (q x : ℤ) (D : Data) (i : ℕ) :
    q*x+slot q D i x = start q x ∨ q*x+slot q D i x = start q x+1 := by
  unfold slot start
  split <;> omega

theorem ends (g : 7 ≤ q) (x : ℤ) : q*x ≤ start q x ∧ start q x+1 < q*(x+1) := by
  unfold start;rw [mul_add,mul_one];omega

theorem apart (g : 7 ≤ q) (l : x < y) : start q x+1 < start q y :=
  ((ends g x).2.trans_le (Int.mul_le_mul_of_nonneg_left (by omega : x+1 ≤ y)
    (by omega : 0 ≤ q))).trans_le (ends g y).1

theorem disjoint (g : 7 ≤ q) (b : ℕ) : proper b (pairs q b) := by
  constructor
  · intro t h
    obtain ⟨x,a,c,rfl⟩ := (in_pairs g).mp h
    exact ⟨(Int.mul_nonneg (by omega : 0 ≤ q) a).trans (ends g x).1, (ends g x).2.trans_le c⟩
  intro t h u a l
  obtain ⟨x,_,_,rfl⟩ := (in_pairs g).mp h
  obtain ⟨y,_,_,rfl⟩ := (in_pairs g).mp a
  rcases lt_trichotomy x y with p|p|p
  · exact apart g p
  · rw [p] at l;omega
  have := apart g p
  omega

theorem fits_budget (g : 7 ≤ q) (l : (b:ℤ) < q ∨ (b:ℤ) ≤ q*k) :
    (pairs q b).card ≤ k := by
  apply Finset.card_image_le.trans
  rw [Int.card_Ico,sub_zero,Int.toNat_le]
  have p : 0 < q := by omega
  have a : (b:ℤ) / q < (k:ℤ)+1 := by
    rw [Int.ediv_lt_iff_lt_mul p,add_mul,one_mul,mul_comm (k:ℤ)]
    have := Int.mul_nonneg p.le (Int.ofNat_nonneg k)
    omega
  omega

end Return.Circles.Exchange

/- The colourings for any two inputs differ only by a choice
   of some of the declared swaps. The permitted set, as well
   as all the inspection counts, is independent of both inputs. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

def swapped (b : ℕ) (s : Finset ℤ) (f g : ℤ → ℕ) :=
  (∀ t ∈ s, (f t = g t ∧ f (t+1) = g (t+1)) ∨ (f t = g (t+1) ∧ f (t+1) = g t)) ∧
  ∀ t, 0 ≤ t → t < (b:ℤ) → t ∉ s → t-1 ∉ s → f t = g t

theorem within_block (g : 7 ≤ q) (h : 0 ≤ x) (a : q*(x+1) ≤ (B i:ℤ))
    (v : q*x ≤ t) (l : t < q*(x+1)) :
    write q B D i t = if q*x+slot q D i x = t then letter i (B i) x else i := by
  have c := Int.mul_nonneg (by omega : 0 ≤ q) h
  have w : q ≤ (B i:ℤ) := by
    have := Int.mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ x+1) (by omega : 0 ≤ q)
    rw [mul_one] at this;omega
  have k := l
  rw [mul_add,mul_one] at k
  obtain ⟨y,m⟩ := split_at (by omega : 0 ≤ t-q*x) (by omega : t-q*x < q) x
  rw [show q*x+(t-q*x)=t by omega] at y m
  simp only [write,Int.emod_eq_of_lt (by omega : 0 ≤ t) (l.trans_le a),
    word,if_neg (not_lt.mpr w),y,m,a,true_and]
  split <;> split <;> first | rfl | omega

theorem at_pair (g : 7 ≤ q) (h : 0 ≤ x) (a : q*(x+1) ≤ (B i:ℤ)) (D : Data) :
    (write q B D i (start q x) = letter i (B i) x ∧ write q B D i (start q x+1) = i) ∨
    (write q B D i (start q x) = i ∧ write q B D i (start q x+1) = letter i (B i) x) := by
  have e := ends g x
  rw [within_block g h a e.1 (by omega),within_block g h a (by omega) e.2]
  rcases adjacent q x D i with o|o
  · exact Or.inl ⟨if_pos o,if_neg (by omega)⟩
  exact Or.inr ⟨if_neg (by omega),if_pos o⟩

theorem outside_pairs (g : 7 ≤ q) (z : 0 ≤ t) (c : t < (B i:ℤ))
    (a : t ∉ pairs q (B i)) (b : t-1 ∉ pairs q (B i)) :
    write q B D i t = write q B E i t := by
  have d := digits (by omega : 0 < q) z
  by_cases h : q*(t/q+1) ≤ (B i:ℤ)
  · have w : start q (t/q) ∈ pairs q (B i) := (in_pairs g).mpr ⟨_,d.1,h,rfl⟩
    have r : ∀ D : Data, q*(t/q)+slot q D i (t/q) ≠ t := by
      intro Y v
      rcases adjacent q (t/q) Y i with y|y
      · exact a (by rwa [←v,y])
      exact b (by rwa [show t-1=start q (t/q) by omega])
    have y := Int.ediv_add_emod t q
    have e : q*(t/q) ≤ t := by omega
    have f : t < q*(t/q+1) := by rw [mul_add,mul_one];omega
    rw [within_block g d.1 h e f,within_block g d.1 h e f,if_neg (r D),if_neg (r E)]
  simp only [write,Int.emod_eq_of_lt z c,word,h,false_and,if_false]

theorem moves_one (g : 7 ≤ q) (B : Budget) (D E : Data) (i : ℕ) :
    swapped (B i) (pairs q (B i)) (write q B D i) (write q B E i) := by
  refine ⟨?_,fun _ v c => outside_pairs g v c⟩
  intro t w
  obtain ⟨x,h,a,rfl⟩ := (in_pairs g).mp w
  rcases at_pair g h a D with ⟨l,r⟩|⟨l,r⟩ <;>
    rcases at_pair g h a E with ⟨m,n⟩|⟨m,n⟩ <;> simp [l,r,m,n]

end Return.Circles.Exchange

/- A much weaker demand than performing only the allowed swaps.
   Remove at most 2c places from the reference. Every intact
   interval must appear somewhere on the other wheel. Its
   destination may depend on the interval. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}

def intact (s : Finset ℤ) (t u : ℤ) :=
  ∀ y : ℤ, 0 ≤ y → y ≤ u → t+y ∉ s

def retains (b c : ℕ) (f g : ℤ → ℕ) :=
  ∃ s : Finset ℤ, s.card ≤ 2*c ∧
    ∀ t u : ℤ, 0 ≤ t → t+u < (b:ℤ) → intact s t u →
      ∃ v, ∀ y, 0 ≤ y → y ≤ u → f (t+y) = g (v+y)

theorem spares {f g : ℤ → ℕ} (h : swapped b s f g) (a : s.card ≤ k) :
    retains b k f g := by
  let t := s.image (fun z => z+1)
  have c : (s ∪ t).card ≤ 2*k := by
    have := Finset.card_union_le s t
    have l : t.card ≤ s.card := Finset.card_image_le
    omega
  refine ⟨_,c,fun x u p d e => ⟨x,fun y l g0 => h.2 (x+y) (by omega) (by omega) ?_ ?_⟩⟩
  · exact fun v => e y l g0 (Finset.mem_union_left _ v)
  intro v
  exact e y l g0 (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨_,v,show x+y-1+1=x+y by omega⟩))

def locations (b m : ℕ) := Finset.Ico (0:ℤ) ((b:ℤ)-m)

theorem gap_in (a : (s.card+1)*(m+1) ≤ b) :
    ∃ t : ℤ, 0 ≤ t ∧ t+m < (b:ℤ) ∧ intact s t m := by
  let V := s ×ˢ Finset.Ico (0:ℤ) ((m:ℤ)+1)
  let W := V.image (fun e => e.1-e.2)
  have v : W.card ≤ s.card*(m+1) := by
    apply Finset.card_image_le.trans
    dsimp only [V]
    rw [Finset.card_product,Int.card_Ico]
    simp
  rw [add_mul,one_mul] at a
  have l : W.card < (locations b m).card := by
    unfold locations
    rw [Int.card_Ico,sub_zero]
    have := Int.toNat_of_nonneg (by omega : 0 ≤ (b:ℤ)-m)
    omega
  have n : ¬ locations b m ⊆ W := fun d => l.not_le (Finset.card_le_card d)
  have p : ∃ t ∈ locations b m, t ∉ W := by
    by_contra h
    push_neg at h
    exact n h
  obtain ⟨t,d,e⟩ := p
  obtain ⟨j,u⟩ := Finset.mem_Ico.mp d
  refine ⟨t,j,by omega,fun y b0 c w => e ?_⟩
  exact Finset.mem_image.mpr ⟨(t+y,y),Finset.mem_product.mpr
    ⟨w,Finset.mem_Ico.mpr ⟨b0,by omega⟩⟩,add_sub_cancel_right _ _⟩

theorem common_word {f g h : ℤ → ℕ} (a : retains b k f g) (c : retains b k f h)
    (w : (4*k+1)*(m+1) ≤ b) :
    ∃ t u, ∀ y : ℤ, 0 ≤ y → y ≤ (m:ℤ) → g (t+y) = h (u+y) := by
  obtain ⟨D,p,y⟩ := a
  obtain ⟨E,q,z⟩ := c
  have l : (D ∪ E).card+1 ≤ 4*k+1 := by have := Finset.card_union_le D E;omega
  obtain ⟨x,v,d,e⟩ := gap_in (s:=D ∪ E) ((Nat.mul_le_mul_right _ l).trans w)
  obtain ⟨t,l⟩ := y _ _ v d (fun j a b h => e j a b (Finset.mem_union_left _ h))
  obtain ⟨u,r⟩ := z _ _ v d (fun j a b h => e j a b (Finset.mem_union_right _ h))
  exact ⟨t,u,fun j a b => (l j a b).symm.trans (r j a b)⟩

end Return.Circles.Exchange

/- On a sufficiently long wheel the answer on the revised
   printing can be obtained from the original alone. Cross out
   at most 2c positions and check whether every surviving word
   would give the answer yes. This is a bounded finite test. -/
open Set Function
namespace Return.Circles.Exchange
open Track Rates Ordering
variable {i j k n r m b : ℕ} {q t u v x y p : ℤ} {U F : Set ℕ}
variable {B R0 C : Budget} {M N L0 : Script} {P Q : Fact} {L : Menu}
variable {D E : Data} {s a : Finset ℤ}
variable {f : Finset ℕ} {W : Choices}

def yesTest (b c : ℕ) (M : Script) (f : Finset ℕ) (r i : ℕ) (W : Choices) :=
  ∃ s ∈ (Finset.Ico (0:ℤ) b).powerset, s.card ≤ 2*c ∧
    ∀ t ∈ locations b (2*r),
      (∀ y ∈ Finset.Icc (0:ℤ) (2*(r:ℤ)), t+y ∉ s) → copy M f r i (t+r) ∈ W

instance yesDec (b c : ℕ) (M : Script) (f : Finset ℕ) (r i : ℕ) (W : Choices) :
    Decidable (yesTest b c M f r i W) := by
  unfold yesTest
  infer_instance

theorem reflects (u : retains b k (M i) (N i)) (l : (4*k+1)*(2*r+1) ≤ b)
    (h : ∀ t, copy N f r i t ∈ W ↔ Q i) :
    yesTest b k M f r i W ↔ Q i := by
  obtain ⟨s,a,w⟩ := u
  have e : ∀ t ∈ locations b (2*r), intact s t (2*(r:ℤ)) →
      (copy M f r i (t+r) ∈ W ↔ Q i) := by
    intro t c d
    obtain ⟨p,z⟩ := Finset.mem_Ico.mp c
    obtain ⟨v,y⟩ := w _ _ p (by omega) d
    have x : reading M (↑f : Set ℕ) r i (t+r) = reading N (↑f : Set ℕ) r i (v+r) := by
      funext o
      have x1 : -(r:ℤ) ≤ o.val.1 := o.property.1.1
      have x2 : o.val.1 ≤ (r:ℤ) := o.property.1.2
      unfold reading
      rw [add_assoc,y (r+o.val.1) (by omega) (by omega),add_assoc]
    rw [←copy_eq,x,copy_eq,h]
  constructor
  · rintro ⟨z,_,m,p⟩
    have y : (s ∪ z).card+1 ≤ 4*k+1 := by have := Finset.card_union_le s z;omega
    obtain ⟨t,v,b0,d⟩ := gap_in (s:=s ∪ z) ((Nat.mul_le_mul_right _ y).trans l)
    have c : t ∈ locations b (2*r) := Finset.mem_Ico.mpr ⟨v,by omega⟩
    apply (e t c (fun y p h q => d y p (by omega) (Finset.mem_union_left _ q))).mp
    apply p t c
    intro y h q
    have a1 := Finset.mem_Icc.mp h
    exact d y a1.1 (by omega) (Finset.mem_union_right _ q)
  intro q
  refine ⟨s ∩ Finset.Ico 0 (b:ℤ),Finset.mem_powerset.mpr (Finset.inter_subset_right _ _),
    (Finset.card_le_card (Finset.inter_subset_left _ _)).trans a,fun t g l => (e t g ?_).mpr q⟩
  intro y a0 b0 z
  have := Finset.mem_Ico.mp g
  exact l y (Finset.mem_Icc.mpr ⟨a0,b0⟩) (Finset.mem_inter.mpr ⟨z,Finset.mem_Ico.mpr ⟨by omega,by omega⟩⟩)

end Return.Circles.Exchange

#print axioms Return.Circles.Exchange.in_pairs
#print axioms Return.Circles.Exchange.adjacent
#print axioms Return.Circles.Exchange.ends
#print axioms Return.Circles.Exchange.apart
#print axioms Return.Circles.Exchange.disjoint
#print axioms Return.Circles.Exchange.fits_budget
#print axioms Return.Circles.Exchange.within_block
#print axioms Return.Circles.Exchange.at_pair
#print axioms Return.Circles.Exchange.outside_pairs
#print axioms Return.Circles.Exchange.moves_one
#print axioms Return.Circles.Exchange.spares
#print axioms Return.Circles.Exchange.gap_in
#print axioms Return.Circles.Exchange.common_word
#print axioms Return.Circles.Exchange.reflects
