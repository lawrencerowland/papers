import Grooves.Variation

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp

/-- Use the nonpositive abscissa on either half of the square. -/
def X (p : Plane) := -|p.1|
def band : Set ℝ := Icc (-1:ℝ) 0

/-- Pointwise information where the connection is fully exposed. -/
structure Reading (f g : Plane → ℝ) (B H : ℝ → ℝ) (e : ℝ) (p : Plane) : Prop where
  inside : X p ∈ band
  same : B (X p) = 0 → f p = g p
  flat : |p.2| ≤ e → (f p+g p)/2 = H (X p) - B (X p)
  opening : |p.2| = e → f p = H (X p) ∨ g p = H (X p)
  apart : e ≤ |p.2| → |f p-g p| = 2*B (X p)

variable {f g : Plane → ℝ} {B H : ℝ → ℝ} {γ : ℝ → Plane} {w : ℝ → ℝ}
    {a b c d z k e : ℝ}

theorem via_gate {u v : ℝ → ℝ} (hw : Charge u v w a b) (h : c ∈ Icc a b)
    (he : u a = v a)
    (h₃ : z ≤ u c ∨ z ≤ v c) (ht : (u b+v b)/2 = z-k) : k ≤ w b-w a := by
  have hL := hw a c le_rfl h.1 h.2
  have hR := hw c b h.1 h.2 le_rfl
  rcases h₃ with h₃|h₃
  · linarith [le_abs_self (u c-u a),neg_le_abs (u b-u c),neg_le_abs (v b-v c),
      neg_le_abs (v c-v a)]
  linarith [le_abs_self (v c-v a),neg_le_abs (v b-v c),neg_le_abs (u b-u c),
    neg_le_abs (u c-u a)]


/-- Either orientation of a half-tent, read from its zero to its peak. -/
theorem stroke (hg : Continuous γ) (hab : a ≤ b)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b)
    (hr : ∀ t ∈ Icc a b, Reading f g B H e (γ t))
    (hl : B (X (γ a)) = 0) (hd : ∀ t ∈ Icc a b, z ≤ H (X (γ t))) :
    B (X (γ b)) + z - H (X (γ b)) ≤ w b-w a := by
  have ha := hr a ⟨le_rfl,hab⟩
  have hb := hr b ⟨hab,le_rfl⟩
  have he := ha.same hl
  rcases le_total e |(γ b).2| with h|h
  · have hu := hw a b le_rfl hab le_rfl
    simp only [Function.comp_apply] at hu
    have hp := abs_sub_le (f (γ b)) (g (γ a)) (g (γ b))
    rw [hb.apart h,abs_sub_comm (g (γ a))] at hp
    rw [he] at hu
    linarith [hd b ⟨hab,le_rfl⟩]
  have hh := hb.flat h
  by_cases hm : |(γ a).2| ≤ e
  · have hv := (abs_le.mp (hw.mean le_rfl hab le_rfl)).1
    simp only [Function.comp_apply] at hv
    linarith [ha.flat hm,hd a ⟨le_rfl,hab⟩]
  have hz : Continuous (fun t => -|(γ t).2|) := by fun_prop
  obtain ⟨c,hc,eh⟩ := intermediate_value_Icc hab hz.continuousOn
    (show -e ∈ Icc (-|(γ a).2|) (-|(γ b).2|) from
      ⟨neg_le_neg (le_of_not_ge hm),neg_le_neg h⟩)
  have hv := (hr c hc).opening (by linarith)
  have hs := hd c hc
  apply via_gate (z:=z) hw hc he
  · rcases hv with hv|hv
    · exact Or.inl (hs.trans_eq hv.symm)
    exact Or.inr (hs.trans_eq hv.symm)
  simp only [Function.comp_apply]
  linarith

theorem back_stroke (hg : Continuous γ) (hab : a ≤ b)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b)
    (hr : ∀ t ∈ Icc a b, Reading f g B H e (γ t))
    (hl : B (X (γ b)) = 0) (hd : ∀ t ∈ Icc a b, z ≤ H (X (γ t))) :
    B (X (γ a)) + z - H (X (γ a)) ≤ w b-w a := by
  let γ' (t : ℝ) := γ (-t)
  let w' (t : ℝ) := -w (-t)
  have ht : Charge (f ∘ γ') (g ∘ γ') w' (-b) (-a) := by
    intro s t hi hj hk
    have hp := hw (-t) (-s) (by linarith) (by linarith) (by linarith)
    simp only [Function.comp_apply,γ',w'] at *
    rw [abs_sub_comm (f (γ (-s))),abs_sub_comm (g (γ (-s)))] at hp
    linarith
  have hh (t) (h : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [h.2],by linarith [h.1]⟩
  have h := stroke (γ:=γ') (by unfold γ';fun_prop) (neg_le_neg hab) ht
    (fun t h => hr _ (hh t h)) (by simpa only [γ',neg_neg] using hl) (fun t h => hd _ (hh t h))
  simpa only [γ',w',neg_neg,neg_sub_neg] using h

/-- A complete tent costs two half-heights less at most the drop of the spine.
    Side exits are allowed between the selected subintervals. -/
theorem tent (hg : Continuous γ) (hab : a ≤ b)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b)
    (hr : ∀ t ∈ Icc a b, Reading f g B H e (γ t))
    (hm : AntitoneOn H band) (hz : B (X (γ a)) = 0) (hz' : B (X (γ b)) = 0)
    (hp : z ∈ Icc (X (γ a)) (X (γ b))) :
    2*B z + H (X (γ b)) - H (X (γ a)) ≤ w b-w a := by
  have hx : Continuous (X ∘ γ) := hg.fst.abs.neg
  obtain ⟨s,t,hs,hst,ht,es,et,hi⟩ := strip_cross hx hab
    (le_refl (X (γ a))) hp.1 hp.2
  obtain ⟨u,v,hu,huv,hv,eu,ev,hj⟩ := strip_cross hx ht et.le hp.2 (le_refl (X (γ b)))
  have ir (l r : ℝ) (hl : a ≤ l) (hr' : r ≤ b) :=
    fun x (h : x ∈ Icc l r) => hr x ⟨hl.trans h.1,h.2.trans hr'⟩
  have hL := hs.trans hst
  have hU := hL.trans hu
  have hV := hU.trans huv
  have hM := hr b ⟨hab,le_rfl⟩
  have hN := hm (hr a ⟨le_rfl,hab⟩).inside (hr t ⟨hL,ht⟩).inside
    (show X (γ a) ≤ X (γ t) from hp.1.trans_eq et.symm)
  have h₁ := stroke (z:=H (X (γ t))) hg hst (hw.restrict hs ht) (ir _ _ hs ht)
    (by change B ((X ∘ γ) s) = 0;rw [es];exact hz)
    (fun x h => hm (ir _ _ hs ht x h).inside (hr t ⟨hL,ht⟩).inside
      ((hi h).2.trans_eq et.symm))
  have h₂ := back_stroke (z:=H (X (γ b))) hg huv (hw.restrict hU hv) (ir _ _ hU hv)
    (by change B ((X ∘ γ) v) = 0;rw [ev];exact hz')
    (fun x h => hm (ir _ _ hU hv x h).inside hM.inside (hj h).2)
  simp only [Function.comp_apply] at et eu ev
  rw [et] at h₁ hN
  rw [eu] at h₂
  linarith [hw.mono ⟨le_rfl,hab⟩ ⟨hs,hst.trans ht⟩ hs,
    hw.mono ⟨hL,ht⟩ ⟨hU,huv.trans hv⟩ hu,hw.mono ⟨hV,hv⟩ ⟨hab,le_rfl⟩ hv]


def tick (m k i : ℕ) : ℝ := ((i:ℝ) - k) / m
def pit (m k i : ℕ) : ℝ := ((i:ℝ) + 1/2 - k) / m

/-- Equal tents on the interval [-1,0]. -/
structure Train (B : ℝ → ℝ) (c η : ℝ) where
  n : ℕ
  hn : 0 < n
  h : ℝ
  hp : 0 < h
  small : 2*h ≤ η
  count : (n:ℝ)*(2*h) = c
  zero : ∀ k ≤ n, ∀ i ≤ k, B (tick n k i) = 0
  deep : ∀ k ≤ n, ∀ i < k, B (pit n k i) = h

theorem across {η : ℝ} (J : Train B c η) (hg : Continuous γ) (hab : a ≤ b)
    (hw : Charge (f ∘ γ) (g ∘ γ) w a b)
    (hr : ∀ t ∈ Icc a b, Reading f g B H e (γ t))
    (hm : AntitoneOn H band) (hH : ∀ x ∈ band, H x ∈ Icc 400 (400+η))
    (he : X (γ b) = 0) : -c*X (γ a)-2*η ≤ w b-w a := by
  have hi := (hr a ⟨le_rfl,hab⟩).inside
  have hx : Continuous (X ∘ γ) := hg.fst.abs.neg
  have hn : 0 < (J.n:ℝ) := by exact_mod_cast J.hn
  let k := ⌊-X (γ a)*J.n⌋₊
  have hl : (k:ℝ) ≤ -X (γ a)*J.n := Nat.floor_le (mul_nonneg (neg_nonneg.mpr hi.2) hn.le)
  have hk : k ≤ J.n := by
    have hh : (k:ℝ) ≤ J.n := hl.trans (mul_le_of_le_one_left hn.le (by linarith [hi.1]))
    exact_mod_cast hh
  have hmore : -X (γ a)*J.n < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h0 : X (γ a) ≤ tick J.n k 0 := by
    rw [tick,Nat.cast_zero,le_div_iff₀ hn]
    linarith
  have hend : tick J.n k k = 0 := by simp [tick]
  let K (i : ℕ) := 2*i*J.h + H (tick J.n k i)
  have hp (i : ℕ) : pit J.n k i ∈ Icc (tick J.n k i) (tick J.n k (i+1)) := by
    simp only [pit,tick,Nat.cast_add,Nat.cast_one,mem_Icc]
    constructor <;> apply div_le_div_of_nonneg_right _ hn.le <;> linarith
  have hs : K k-K 0 ≤ w b-w a := by
    apply slices (n:=k) hx hab hw.mono (tick J.n k) K h0
      (hend.trans he.symm).le (fun i _ => (hp i).1.trans (hp i).2)
    intro i hui u v hu huv hv eu ev
    simp only [Function.comp_apply] at eu ev
    have hh := tent (z:=pit J.n k i) hg huv (hw.restrict hu hv)
      (fun r h => hr r ⟨hu.trans h.1,h.2.trans hv⟩) hm
      (by rw [eu,J.zero k hk i hui.le]) (by rw [ev,J.zero k hk _ hui])
      (by rw [eu,ev]; exact hp i)
    rw [J.deep k hk i hui,eu,ev] at hh
    unfold K
    push_cast
    linarith
  have hfirst : tick J.n k 0 ∈ band :=
    ⟨hi.1.trans h0,div_nonpos_of_nonpos_of_nonneg (by simp) hn.le⟩
  have hh := mul_lt_mul_of_pos_right hmore (show 0 < 2*J.h by linarith [J.hp])
  rw [mul_assoc,J.count] at hh
  unfold K at hs
  rw [hend,Nat.cast_zero] at hs
  linarith [(hH _ hfirst).2,(hH 0 (by norm_num [band])).1,J.small]

end Sharp
end Grooves
