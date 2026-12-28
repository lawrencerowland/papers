import Certificate.Four

noncomputable section
namespace Route

def Legal (g : Fee) (P : Prices) := ∀ p ∈ P, Allowed g p

variable {g : Fee} {A B t u L ε : ℝ} {P : Prices} {n : ℕ}

theorem Works.finds (h : Works scale 412 A B t u P) : Finds A B t u P := by
  classical
  intro F hF L ha hb hq hv
  obtain ⟨y,hy,hyL⟩ := hq
  have ne : hF.1.toFinset.Nonempty := ⟨y,hF.1.mem_toFinset.mpr hy.1⟩
  have all : ∀ p : Fee, ∃ x, Reports F p 412 x := by
    intro p
    obtain ⟨x,hx,he⟩ := Finset.exists_min_image _ (cost p) ne
    exact report_exists (p := p) (F := F) (x := x)
      ⟨hF.1.mem_toFinset.mp hx,fun z hz => he z (hF.1.mem_toFinset.mpr hz)⟩ _
  choose X hX using all
  obtain ⟨q,hp,he,hc⟩ := h F L ha hb ⟨y,hy,hyL⟩ hv X (fun p _ => hX p)
  refine ⟨q,hp,X q,(hX q).1,he,hc F ?_ (fun p _ => (hX p).1)⟩
  intro z hz hb'
  exact ha.trans ((show Quote F (test scale 0) L from ⟨y,hy,hyL⟩).bound scale_inc scale_center z hz hb')

theorem near_window (hp : Legal scale P) (h : Finds A B t u P)
    (ha : 1 < A) (ht : 0 < t) (hu : t ≤ u) (hb : t*B ≤ 1)
    (hL : A ≤ L) (hB : L ≤ B) (he : 0 < ε) :
    ∃ p ∈ P, t*L-ε ≤ spread p ∧ spread p ≤ u*L+ε := by
  have hl := ha.trans_le hL
  have h₁ := mul_pos ht (show 0 < L by linarith)
  have h₂ := (mul_le_mul_of_nonneg_left hB ht.le).trans hb
  have h₃ := mul_le_mul_of_nonneg_right hu (show 0 ≤ L by linarith)
  obtain ⟨δ,hd,dx⟩ := exists_between (lt_min h₁ (show 0 < ε/2 by linarith))
  have hd' := (lt_min_iff.mp dx).1
  have he' := (lt_min_iff.mp dx).2
  have hr : 0 < 1+u := by linarith
  obtain ⟨e,he₁,he₂⟩ := exists_between (div_pos hd hr)
  have hF := four_valid hl hd hd' h₂ h₃ he₁
  obtain ⟨p,pp,x,hx,hc,hr'⟩ :=
    h _ hF L hL hB (four_first hd hd' h₃ he₁) (four_available ht hd hd' h₃ he₁)
  obtain ⟨left,right⟩ := need_window (hp _ pp) h₁.le h₂ he₁
    ((lt_div_iff₀' hr).mp he₂) hx hc hr'
  exact ⟨p,pp,by linarith,by linarith⟩

theorem must_cover (hp : Legal scale P) (h : Finds A B t u P)
    (ha : 1 < A) (ht : 0 < t) (hu : t ≤ u) (hb : t*B ≤ 1) :
    Covers A B t u (P.image spread) := by
  classical
  intro L hL hB
  let gap (p : Fee) := max (t*L-spread p) (spread p-u*L)
  have hit := fun ε (he : 0 < ε) => near_window hp h ha ht hu hb hL hB he
  obtain ⟨p,hp',_⟩ := hit 1 one_pos
  obtain ⟨p₀,hp₀,hmin⟩ := P.exists_min_image gap ⟨p,hp'⟩
  have h₀ : gap p₀ ≤ 0 := by
    by_contra! bad
    obtain ⟨q,hq,a,b⟩ := hit (gap p₀/2) (by linarith)
    have k : gap q ≤ gap p₀/2 := max_le (by linarith) (by linarith)
    linarith [hmin q hq]
  obtain ⟨a,b⟩ := max_le_iff.mp h₀
  exact ⟨spread p₀,Finset.mem_image_of_mem _ hp₀,by linarith,by linarith⟩

theorem unavoidable (hp : Legal scale P) (h : Finds A B t u P)
    (ha : 1 < A) (hab : A ≤ B) (ht : 0 < t) (hu : t ≤ u) (hb : t*B ≤ 1)
    (hn : P.card ≤ n) : B ≤ A*(u/t)^n := by
  have hc := must_cover hp h ha ht hu hb
  exact width_le (by linarith : 0 < A) ht hu hab hc (Finset.card_image_le.trans hn)

theorem construct_panel (hg : Monotone g) {b : ℝ} (hz : g b = 0)
    (ha : 0 < A) (hab : A ≤ B) (ht : 0 < t) (hu : t ≤ u) (hn : 0 < n)
    (h : B ≤ A*(u/t)^n) :
    ∃ P : Prices, P.card ≤ n ∧ Legal g P ∧ Works g b A B t u P := by
  obtain ⟨M,hm,hp,hc⟩ := (cover_criterion ha hab ht hu hn).mpr h
  exact ⟨batch g M,(batch_size _ _).trans hm,
    fun _ hx => batch_allowed hg hx,cover_works hg hz ht hu hp hc⟩

theorem exact_count (ha : 1 < A) (hab : A ≤ B)
    (ht : 0 < t) (hu : t ≤ u) (hb : t*B ≤ 1) (hn : 0 < n) :
    (∃ P : Prices, P.card ≤ n ∧ Legal scale P ∧ Works scale 412 A B t u P) ↔
      B ≤ A*(u/t)^n := by
  constructor
  · rintro ⟨P,hp,he,h⟩
    exact unavoidable he h.finds ha hab ht hu hb hp
  exact construct_panel scale_inc scale_center (by linarith) hab ht hu hn

theorem even_all_ties (ha : 1 < A) (hab : A ≤ B)
    (ht : 0 < t) (hu : t ≤ u) (hb : t*B ≤ 1) (hn : 0 < n) :
    (∃ P : Prices, P.card ≤ n ∧ Legal scale P ∧ Finds A B t u P) ↔
      B ≤ A*(u/t)^n := by
  constructor
  · rintro ⟨P,hp,he,h⟩
    exact unavoidable he h ha hab ht hu hb hp
  intro h
  obtain ⟨P,hp,he,hw⟩ := (exact_count ha hab ht hu hb hn).mpr h
  exact ⟨P,hp,he,hw.finds⟩

theorem no_finite (hp : Legal scale P) :
    ¬ Finds 5 7 0.1 0.1 P := by
  intro h
  have hl := unavoidable hp h (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (le_refl _)
  norm_num at hl

theorem four_suffice :
    ∃ P : Prices, P.card ≤ 4 ∧ Legal scale P ∧ Works scale 412 5 7 0.10 0.11 P :=
  (exact_count (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

theorem three_fail (hp : Legal scale P) (hn : P.card ≤ 3) :
    ¬ Finds 5 7 0.10 0.11 P := by
  intro h
  have hl := unavoidable hp h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hn
  norm_num at hl

end Route
