import Certificate.Indistinguishable
import Certificate.Grid
import Mathlib.Data.Real.Archimedean

noncomputable section
namespace Route.Fixed
open Route.Adversary

def Reveals (T : ℝ) (P : Prices) :=
  ∀ F : Menu, F.Finite → (∀ y ∈ F, Normal y) →
    ∀ L, 5 ≤ L → L ≤ 5.4 → Floor F 412 1 1 L →
    (∃ x, Guarded F 412 1 1 1.1 x) →
    ∃ p ∈ P, ∃ y, Wins F p y ∧ Robust F 412 1 T y

/-- The only promise here is for finding a suitable displayed option.
A separate lower-bound test can validate any returned candidate unconditionally. -/
def Offers (T : ℝ) (P : Prices) :=
  ∀ (F : Menu) L, 5 ≤ L → L ≤ 5.4 → Floor F 412 1 1 L →
    (∃ x, Guarded F 412 1 1 1.1 x) →
    ∀ X : Answers, (∀ p ∈ P, Wins F p (X p)) → ∃ p ∈ P, Guarded F 412 1 1 T (X p)

def Bad (T L : ℝ) (x : Pair) :=
  Normal x ∧ L ≤ optimistic 412 1 1 x ∧ (Safe 412 1 x → T*L < x.1)

def Hits (T L : ℝ) (p : Fee) :=
  ∀ x, Bad T L x → cost p (target L L) ≤ cost p x

def capable (T : ℝ) (p : Fee) : Set ℝ := {L | 5 ≤ L ∧ L ≤ 5.4 ∧ Hits T L p}
def reach (T : ℝ) (p : Fee) := 1.1 * sSup (capable T p)

variable {F : Menu} {S : Prices} {p : Fee} {T L U : ℝ} {n : ℕ}

theorem Offers.reveals (h : Offers T S) : Reveals T S := by
  classical
  intro F hf _ L ha hb hl av
  obtain ⟨y,hy,hj,hh⟩ := hl
  have ne : hf.toFinset.Nonempty := ⟨y,hf.mem_toFinset.mpr hy⟩
  have all (p : Fee) : ∃ x, Wins F p x := by
    obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image _ (cost p) ne
    exact ⟨x,hf.mem_toFinset.mp hx,fun z hz => hmin z (hf.mem_toFinset.mpr hz)⟩
  choose X hX using all
  obtain ⟨p,hp,hg⟩ := h F L ha hb ⟨y,hy,hj,hh⟩ av X (fun p _ => hX p)
  exact ⟨p,hp,X p,hX p,hg.robust⟩

theorem must_hit (h : Reveals T S) (ha : 5 ≤ L) (hb : L ≤ 5.4) :
    ∃ p ∈ S, Hits T L p := by
  classical
  by_contra! no
  have he : ∀ p ∈ S, ∃ y, Bad T L y ∧ cost p y < cost p (target L L) := by
    intro p hp
    have ne := no p hp
    unfold Hits at ne
    push Not at ne
    exact ne
  choose! X hx hcost using he
  let M := X '' (S : Set Fee)
  have hv : ∀ y ∈ M, Bad T L y := by
    rintro _ ⟨p,hp,rfl⟩
    exact hx p hp
  let F := finish M L L
  have f : F.Finite := ((S.finite_toSet.image X).insert _).insert _
  have ref : optimistic 412 1 1 (edge L) = L :=
    possible_eq zero_le_one zero_le_one (by simp [Possible,edge])
  have hn : ∀ y ∈ F, Normal y := by
    rintro y (rfl|rfl|hy)
    · exact normal ha hb (extras (A:=L) (B:=L) le_rfl le_rfl (Or.inl rfl)).1
    · exact normal ha hb (extras (A:=L) (B:=L) le_rfl le_rfl (Or.inl rfl)).2
    exact (hv _ hy).1
  have hl : Floor F 412 1 1 L := by
    refine ⟨edge L,Or.inl rfl,ref,?_⟩
    rintro y (rfl|rfl|hy)
    · exact ref.ge
    · refine le_trans ?_ (le_max_left _ _)
      simp only [target]
      linarith
    exact (hv y hy).2.1
  have av : Guarded F 412 1 1 1.1 (target L L) := by
    refine ⟨Or.inr (Or.inl rfl),?_,(secure_iff zero_le_one zero_le_one
      (by norm_num) hl).mpr le_rfl⟩
    simp only [Safe,target]
    linarith
  obtain ⟨p,hp,y,hw,_,hs,hr⟩ := h F f hn L ha hb hl ⟨_,av⟩
  rcases hw.1 with h₁|h₁|h₁
  · rw [h₁] at hs
    simp only [Safe,edge] at hs
    linarith
  · have hh := hw.2 (X p) (Or.inr (Or.inr ⟨p,hp,rfl⟩))
    rw [h₁] at hh
    exact (hcost p hp).not_ge hh
  have hu := hr (edge L) (Or.inl rfl) (by simp [Possible,edge])
  exact ((hv _ h₁).2.2 hs).not_ge hu

theorem limited (ht : 1.1 ≤ T) (hl : L ∈ capable T p) (hu : U ∈ capable T p) :
    1.1*U ≤ T*L := by
  obtain ⟨a,b,h⟩ := hl
  obtain ⟨c,d,j⟩ := hu
  by_contra! big
  obtain ⟨δ,hd,he⟩ := exists_between (show 0 < (1.1*U-T*L)/2 by linarith)
  have hm := mul_le_mul_of_nonneg_right ht (show 0 ≤ L by linarith)
  have s : Bad T L (T*L+δ,412-1.1*U) := by
    refine ⟨?_,le_trans ?_ (le_max_left _ _),?_⟩
    · simp only [Normal]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · dsimp; linarith
    dsimp; intro _; linarith
  have r : Bad T U (1.1*L+δ,412-1.1*L) := by
    refine ⟨?_,le_trans ?_ (le_max_left _ _),?_⟩
    · simp only [Normal]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · dsimp; linarith
    simp only [Safe];intro hh;linarith
  have h₁ := h _ s
  have h₂ := j _ r
  simp only [cost,target] at h₁ h₂
  linarith

theorem reach_interval (ht : 1.1 ≤ T) (hl : L ∈ capable T p) :
    1.1*L ≤ reach T p ∧ reach T p ≤ T*L := by
  have hbd : BddAbove (capable T p) := ⟨5.4,fun _ h => h.2.1⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup hbd hl) (by norm_num),?_⟩
  unfold reach
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 1.1)]
  exact csSup_le ⟨L,hl⟩ (fun _ he => (le_div_iff₀' (by norm_num : (0:ℝ) < 1.1)).mpr
    (limited ht hl he))

theorem necessity (h : Reveals T S) (ht : 1.1 ≤ T) (hn : S.card ≤ n) :
    (5.4:ℝ) ≤ 5*(T/1.1)^n := by
  classical
  have he : Covers 5 5.4 1.1 T (S.image (reach T)) := by
    intro L ha hb
    obtain ⟨p,hp,hc⟩ := must_hit h ha hb
    exact ⟨_,Finset.mem_image_of_mem _ hp,reach_interval ht ⟨ha,hb,hc⟩⟩
  exact width_le (by norm_num) (by norm_num) ht (by norm_num) he (Finset.card_image_le.trans hn)

theorem enough (ht : 1.1 ≤ T) (hn : 0 < n) (he : (5.4:ℝ) ≤ 5*(T/1.1)^n) :
    ∃ P : Prices, P.card ≤ n ∧ (∀ p ∈ P, Allowed (linear 1 412) p) ∧ Offers T P := by
  classical
  obtain ⟨M,hc,_,hd⟩ := (cover_criterion (by norm_num : (0:ℝ) < 5) (by norm_num)
    (by norm_num) ht hn).mpr he
  let fee (U : ℝ) := hinge 1 (412-U)
  refine ⟨M.image fee,Finset.card_image_le.trans hc,?_,?_⟩
  · intro p hp
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hp
    exact hinge_allowed zero_le_one le_rfl _ _
  rintro F L ha hb hl ⟨z,hz,hs,hg⟩ X hx
  have bound := (secure_iff zero_le_one zero_le_one (by norm_num) hl).mp hg
  obtain ⟨U,hm,h₁,h₂⟩ := hd L ha hb
  have hq := Finset.mem_image_of_mem fee hm
  have hw := hx _ hq
  have hw' : Wins F (hinge (1/1) (412-1*U)) (X (fee U)) := by simpa only [div_one,one_mul] using hw
  obtain ⟨h₃,h₄⟩ := (detect zero_lt_one hw').mpr ⟨z,hz,bound.trans h₁,hs⟩
  exact ⟨_,hq,hw.1,h₄,(secure_iff zero_le_one zero_le_one (by linarith) hl).mpr
    (h₃.trans h₂)⟩

theorem exact_presets (ht : 1.1 ≤ T) (hn : 0 < n) :
    (∃ P : Prices, P.card ≤ n ∧ Offers T P) ↔ (5.4:ℝ) ≤ 5*(T/1.1)^n := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨P,hp,he⟩
    exact necessity he.reveals ht hp
  obtain ⟨P,hp,_,he⟩ := enough ht hn h
  exact ⟨P,hp,he⟩

theorem nine_suffice :
    ∃ P : Prices, P.card ≤ 9 ∧ (∀ p ∈ P, Allowed (linear 1 412) p) ∧ Offers 1.11 P :=
  enough (by norm_num) (by norm_num) (by norm_num)

theorem eight_fail (hn : S.card ≤ 8) : ¬ Reveals 1.11 S := by
  intro h
  have he := necessity h (by norm_num) hn
  norm_num at he

end Route.Fixed
