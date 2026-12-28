import Certificate.Narrow
import Mathlib.Data.Set.Card

noncomputable section
namespace Route.Adversary

/-- Every query can depend on the complete list of earlier winning sets.
The latest answer is at the head of the list. -/
abbrev Plan := List Menu → Fee
def winners (F : Menu) (p : Fee) : Menu := {x | Wins F p x}

def log (P : Plan) (F : Menu) : ℕ → List Menu
  | 0 => []
  | n+1 => let h := log P F n
           winners F (P h) :: h

def Stable (P : Plan) (F : Menu) (n m : ℕ) (A B : ℝ) :=
  ∀ G : Menu, F ⊆ G → G ⊆ F ∪ Zone m A B →
    log P G n = log P F n ∧ ∀ S ∈ log P G n, S ⊆ F

def Prepared (F : Menu) (n : ℕ) (B : ℝ) :=
  F.Finite ∧ F.ncard ≤ n+1 ∧ (7,405) ∈ F ∧ ∀ x ∈ F, Normal x ∧ Old B x

variable {P : Plan} {F G : Menu} {p : Fee} {n m : ℕ} {A B C D : ℝ}
  {x y : Pair}

theorem same_winners (h₁ : F ⊆ G) (h₂ : G ⊆ F ∪ Zone m C D) (hy : y ∈ F)
    (hc : ∀ z ∈ Zone m C D, cost p y < cost p z) :
    winners G p = winners F p := by
  ext z
  constructor
  · intro hz
    have he : z ∈ F := by
      rcases h₂ hz.1 with ha|ha
      · exact ha
      exact (not_lt.mpr (hz.2 _ (h₁ hy)) (hc _ ha)).elim
    exact ⟨he,fun t ht => hz.2 _ (h₁ ht)⟩
  intro hz
  refine ⟨h₁ hz.1,?_⟩
  intro t ht
  rcases h₂ ht with he|he
  · exact hz.2 _ he
  exact (hz.2 _ hy).trans (hc _ he).le

theorem Stable.step (h : Stable P F n (m+1) A B) (ii : Inside m A B C D)
    (hy : y ∈ Zone (m+1) A B) (hc : ∀ z ∈ Zone m C D,
      cost (P (log P F n)) y < cost (P (log P F n)) z) :
    Stable P (insert y F) (n+1) m C D := by
  intro G hi ho
  have hs : F ⊆ insert y F := Set.subset_insert _ _
  have hs' : insert y F ⊆ F ∪ Zone (m+1) A B := by
    rintro z (rfl | hz)
    · exact Or.inr hy
    exact Or.inl hz
  have ht : G ⊆ F ∪ Zone (m+1) A B := by
    intro z hz
    exact (ho hz).elim (fun e => hs' e) (fun e => Or.inr (ii.smaller e))
  obtain ⟨hG,hG'⟩ := h G (hs.trans hi) ht
  have hi' := (h _ hs hs').1
  have hw := same_winners hi ho (Set.mem_insert _ _) hc
  refine ⟨?_,?_⟩
  · simp only [log,hG,hi',hw]
  rw [log]
  intro S hm
  rcases List.mem_cons.mp hm with he|he
  · rw [he,hG,hw]
    exact fun _ hz => hz.1
  exact (hG' _ he).trans hs

theorem prepared_zero : Prepared {(7,405)} 0 5.4 := by
  refine ⟨Set.finite_singleton _,by simp,by simp,?_⟩
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  norm_num [Normal,Old,Safe,optimistic]

theorem Prepared.step (h : Prepared F n B) (ha : 5 ≤ A) (hb : B ≤ 5.4)
    (hd : D ≤ B) (hy : y ∈ Zone m A B) (ho : Old D y) :
    Prepared (insert y F) (n+1) D := by
  refine ⟨h.1.insert _,(Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right h.2.1 1),Or.inr h.2.2.1,?_⟩
  rintro z (rfl|hz)
  · exact ⟨normal ha hb hy,ho⟩
  obtain ⟨he,hu,hw⟩ := h.2.2.2 _ hz
  exact ⟨he,hd.trans hu,fun hs => by linarith [hw hs]⟩

theorem survive (P : Plan) (n m : ℕ) :
    ∃ F A B, 5 ≤ A ∧ A < B ∧ B ≤ 5.4 ∧ B-A = 0.4/9^n ∧
      Prepared F n B ∧ Stable P F n m A B := by
  induction n generalizing m with
  | zero =>
    exact ⟨{(7,405)},5,5.4,le_rfl,by norm_num,le_rfl,by norm_num,prepared_zero,
      fun G _ _ => ⟨rfl,by simp [log]⟩⟩
  | succ n ih =>
    obtain ⟨F,A,B,ha,hab,hb,hw,hf,h⟩ := ih (m+1)
    obtain ⟨C,D,ii,h₄,y,hy,ho,hc⟩ :=
      narrow (P (log P F n)) m ha hb hab
    refine ⟨insert y F,C,D,ha.trans ii.1,ii.2.1,ii.2.2.1.trans hb,?_,
      hf.step ha hb ii.2.2.1 hy ho,h.step ii hy hc⟩
    rw [h₄,hw,pow_succ]
    field_simp

end Route.Adversary
