import Water.Regularity

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Real ENNReal Gradient
namespace Water
open MountainPasses
open scoped ContDiff
open Probe
namespace Hills

/-! A smooth terrain realizing the exact indistinguishability recursion.
The vertical width w corresponds to a horizontal radius √w/4. -/

def diskSize (w : ℝ) := Real.sqrt w / 4
def narrower (σ : ℝ → ℝ) (C w : ℝ) := w*σ (Real.sqrt w)/(4096*C)

def ready (σ : ℝ → ℝ) (w : ℝ) : Set (ℂ → ℝ) :=
  {u | Tiny σ u ∧ Quiet u (2*diskSize w)}

variable {σ : ℝ → ℝ} {C w d : ℝ} {u : ℂ → ℝ}

theorem size_facts (hp : 0 < w) (hw : w ≤ 1/1024) :
    0 < diskSize w ∧ diskSize w ≤ 1/32 ∧ (diskSize w)^2 = w/16 := by
  have hh : Real.sqrt w ≤ 1/32 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  unfold diskSize
  exact ⟨by positivity,by linarith,by rw [div_pow,Real.sq_sqrt hp.le]; ring⟩

theorem narrower_facts (hs : Modulus σ) (hc : CapCost C)
    (hp : 0 < w) (hw : w ≤ 1/1024) :
    0 < narrower σ C w ∧ 16*narrower σ C w ≤ w ∧
    2*diskSize (narrower σ C w) ≤ diskSize w/2 ∧
    16*(2*narrower σ C w)*C ≤ (diskSize w)^2*σ (diskSize w) := by
  have hc' : 0 < C := by linarith [hc.one]
  have ht : Real.sqrt w ∈ Icc (0:ℝ) 1 :=
    ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by linarith)⟩
  have hpos := hs.pos (Real.sqrt_pos.mpr hp) ht.2
  have hu : σ (Real.sqrt w) ≤ 1 :=
    (hs.mono ht (right_mem_Icc.mpr zero_le_one) ht.2).trans_eq hs.one
  have h1 : 0 < narrower σ C w := by unfold narrower; positivity
  have h2 : 16*narrower σ C w ≤ w := by
    rw [narrower,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [hc.one]
  refine ⟨h1,h2,?_,?_⟩
  · have hh : Real.sqrt (narrower σ C w) ≤ Real.sqrt w/4 := by
      rw [Real.sqrt_le_iff,div_pow,Real.sq_sqrt hp.le]
      exact ⟨by positivity,by linarith⟩
    unfold diskSize
    linarith
  obtain ⟨_,_,hr⟩ := size_facts hp hw
  have hσ : (1/4)*σ (Real.sqrt w) ≤ σ (diskSize w) := by
    rw [show diskSize w = (1/4)* Real.sqrt w by unfold diskSize;ring]
    exact lower_scale (a := 1/4) hs (by norm_num) ht
  have he : 16*(2*narrower σ C w)*C = w*σ (Real.sqrt w)/128 := by
    unfold narrower
    field_simp
    ring
  rw [he,hr]
  nlinarith

theorem shift_move (hs : Modulus σ) (hc : CapCost C)
    (hp : 0 < w) (hw : w ≤ 1/1024) (hu : u ∈ ready σ w)
    (hd : |d| ≤ 2*narrower σ C w) :
    (u + bump (diskSize w) d) ∈ ready σ (narrower σ C w) ∧
      Move observe saddle w d u (u + bump (diskSize w) d) := by
  obtain ⟨h1,h2,h3,h4⟩ := narrower_facts hs hc hp hw
  obtain ⟨hr,hr',hr2⟩ := size_facts hp hw
  have hd' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by norm_num : (0:ℝ) ≤ 16)) (by linarith [hc.one] : 0 ≤ C)).trans h4
  obtain ⟨htu,hq⟩ := hu
  let v := u + bump (diskSize w) d
  have hv : Tiny σ v := htu.add hs hc hr hr' hq hd'
  have he : land v 0 = land u 0 + d := by
    rw [land_apply,land_apply,show v 0 = u 0 + d by
      unfold v; rw [Pi.add_apply,bump_small hr (by rw [norm_zero]; positivity)]]
    ring
  refine ⟨⟨hv,fun z hz => hq.plus hr d z (hz.trans_le h3)⟩,?_,?_⟩
  · rw [hv.saddle_eq,htu.saddle_eq,he]
  intro t ht
  refine dry_unchanged hv.smooth_land.continuous.continuousOn
    htu.smooth_land.continuous.continuousOn ?_ ht
  intro z _ hn
  have hz : ‖z‖ < diskSize w := by
    by_contra! hl
    apply hn
    simp only [land_apply,Pi.add_apply,bump_large hr hl,add_zero]
  have hsmall := hz.le.trans hr'
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
  rw [htu.saddle_eq]
  have hL := abs_le.mp (htu.shift hsmall)
  have hR := abs_le.mp (hv.shift hsmall)
  have hb := abs_le.mp hd
  change |land v z - _| < _ ∧ _
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;> linarith


def widths (σ : ℝ → ℝ) (C : ℝ) : ℕ → ℝ
  | 0 => 1/1024
  | n+1 => narrower σ C (widths σ C n)

theorem width_range (hs : Modulus σ) (hc : CapCost C) (n : ℕ) :
    0 < widths σ C n ∧ widths σ C n ≤ 1/1024 := by
  induction n with
  | zero => norm_num [widths]
  | succ n ih =>
    obtain ⟨ha,hb,_⟩ := narrower_facts hs hc ih.1 ih.2
    rw [widths]
    exact ⟨ha,by linarith [ih.2]⟩

theorem hidden_hills (hs : Modulus σ) (hc : CapCost C) :
    Hidden (fun k => ready σ (widths σ C k)) observe saddle (widths σ C) := by
  have hw := width_range hs hc
  refine ⟨fun k => (hw k).1,?_,?_,?_⟩
  · intro k
    obtain ⟨ha,hb,_⟩ := narrower_facts hs hc (hw k).1 (hw k).2
    rw [widths]; linarith
  · intro k u hu
    refine ⟨_,shift_move hs hc (hw k).1 (hw k).2 hu ?_⟩
    rw [abs_neg,abs_of_pos (mul_pos (by norm_num) (hw (k+1)).1),widths]
  intro k u hu
  refine ⟨_,shift_move hs hc (hw k).1 (hw k).2 hu ?_⟩
  rw [abs_of_pos (mul_pos (by norm_num) (hw (k+1)).1),widths]

theorem hidden_pair (hs : Modulus σ) (hc : CapCost C) {n : ℕ} (p : Plan n) :
    ∃ u v : ℂ → ℝ, Tiny σ u ∧ Tiny σ v ∧
      p.agree (observe u) (observe v) ∧ saddle v - saddle u = 4*widths σ C (n+1) := by
  have h0 : (0 : ℂ → ℝ) ∈ ready σ (widths σ C 0) := ⟨zero_tiny hs,fun _ _ => rfl⟩
  obtain ⟨u,hu,v,hv,ha,hgap,_⟩ := alternatives (hidden_hills hs hc) p 0 h0
  rw [zero_add] at hgap
  exact ⟨u,v,hu.1,hv.1,ha,hgap⟩

/-- An unconditional obstruction on smooth terrains, with fixed constants.
The answers are exact normalized dry areas, allowing every real waterline. -/
theorem adaptive_lower :
    ∃ K γ C : ℝ, 1 ≤ K ∧ 0 < γ ∧ 1 ≤ C ∧
      ∀ {σ : ℝ → ℝ}, Modulus σ → ∀ n : ℕ, ∀ p : Plan n,
      ∃ f g : ℂ → ℝ, Controlled σ K γ f ∧ Controlled σ K γ g ∧
        p.agree (dry f) (dry g) ∧
        passHeight g peak (-peak) - passHeight f peak (-peak) = 4*widths σ C (n+1) ∧
        0 < widths σ C (n+1) := by
  obtain ⟨K,γ,hK,hγ,hb⟩ := controls
  obtain ⟨C,hc⟩ := cost_exists
  refine ⟨K,γ,C,hK,hγ,hc.one,?_⟩
  intro σ hs n p
  obtain ⟨u,v,hu,hv,ha,hgap⟩ := hidden_pair hs hc p
  exact ⟨land u,land v,hb hs hu,hb hs hv,ha,hgap,(width_range hs hc _).1⟩

end Hills
end Water
