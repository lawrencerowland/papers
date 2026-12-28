import Grooves.Walk

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape

/-- The primitive inequalities of Account, before imposing a budget. -/
def Pays (w h : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ d → w s ≤ w t ∧ h s - h t ≤ w t - w s

variable {w h z : ℝ → ℝ} {d b k c : ℝ} {n : ℕ}

/-- A continuous scalar observable must cross the designated levels in order,
    even on a route that backtracks. Only the rises from troughs to rims count.
    The quantity w+h pays for ascent. -/
theorem repeated_rise (hw : Pays w h d)
    (hc : c ∈ Icc (0:ℝ) d) (hz : Continuous z)
    (r p : ℕ → ℝ) (h0 : z 0 ≤ r 0) (he : r n ≤ z c)
    (ho : ∀ i < n, r i ≤ p i ∧ p i ≤ r (i+1))
    (hr : ∀ i < n, ∀ u v, z u = p i → z v = r (i+1) → k ≤ h v - h u) :
    h 0 - h c + n*k ≤ w c - w 0 := by
  have hm : MonotoneOn r (Icc 0 n) := by
    intro i hi j hj hij
    have hjn := hj.2
    clear hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      obtain ⟨h1,h2⟩ := ho j (by omega)
      exact (ih (by omega)).trans (h1.trans h2)
  have hit (i : ℕ) (hi : i ≤ n) :
      ∃ t ∈ Icc (0:ℝ) c, z t = r i ∧ (i:ℝ)*k ≤ w t + h t - (w 0 + h 0) := by
    induction i with
    | zero =>
      have hze := (hm ⟨Nat.zero_le _, Nat.zero_le n⟩ ⟨Nat.zero_le _, le_rfl⟩ hi).trans he
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hc.1 hz.continuousOn
        (show r 0 ∈ Icc (z 0) (z c) from ⟨h0,hze⟩)
      refine ⟨t,ht,eq,?_⟩
      push_cast
      linarith [(hw 0 t le_rfl ht.1 (ht.2.trans hc.2)).2]
    | succ i ih =>
      obtain ⟨t,ht,et,ha⟩ := ih (by omega)
      obtain ⟨h₁,h₂⟩ := ho i hi
      have hend := (hm ⟨Nat.zero_le _,hi⟩ ⟨Nat.zero_le _,le_rfl⟩ hi).trans he
      obtain ⟨u,hu,eu⟩ := intermediate_value_Icc ht.2 hz.continuousOn
        (show p i ∈ Icc (z t) (z c) from ⟨et.trans_le h₁,h₂.trans hend⟩)
      obtain ⟨v,hv,ev⟩ := intermediate_value_Icc hu.2 hz.continuousOn
        (show r (i+1) ∈ Icc (z u) (z c) from ⟨eu.trans_le h₂,hend⟩)
      have htu := (hw t u ht.1 hu.1 (hu.2.trans hc.2)).2
      have huv := (hw u v (ht.1.trans hu.1) hv.1 (hv.2.trans hc.2)).1
      refine ⟨v,⟨(ht.1.trans hu.1).trans hv.1,hv.2⟩,ev,?_⟩
      push_cast
      linarith [hr i hi u v eu ev]
  obtain ⟨t,ht,_,ha⟩ := hit n le_rfl
  linarith [(hw t c ht.1 ht.2 hc.2).2]

theorem reverse_pays (hw : Pays w h d) :
    Pays (fun s => -w (d-s)-h (d-s)) (fun s => h (d-s)) d := by
  intro s t h0 hst hd
  obtain ⟨i,j⟩ := hw (d-t) (d-s) (by linarith) (by linarith) (by linarith)
  constructor <;> linarith

/-- Use both summits, allowing a completely arbitrary line of approach. -/
theorem two_sides (hw : Pays w h d) (hc : c ∈ Icc (0:ℝ) d) (hz : Continuous z)
    (r p : ℕ → ℝ) (h0 : z 0 ≤ r 0) (hd : z d ≤ r 0) (he : r n ≤ z c)
    (ho : ∀ i < n, r i ≤ p i ∧ p i ≤ r (i+1))
    (hr : ∀ i < n, ∀ u v, z u = p i → z v = r (i+1) → k ≤ h v - h u) :
    h 0 - h c + 2*n*k ≤ w d - w 0 := by
  have h1 := repeated_rise hw hc hz r p h0 he ho hr
  have hc' : d-c ∈ Icc (0:ℝ) d := ⟨by linarith [hc.2],by linarith [hc.1]⟩
  have hz' : Continuous (fun s => z (d-s)) := by fun_prop
  have h2 := repeated_rise (k:=k) (reverse_pays hw) hc' hz' r p
    (by simpa only [sub_zero] using hd) (n:=n) (by simpa only [sub_sub_cancel] using he) ho
    (fun i hi u v => hr i hi (d-u) (d-v))
  simp only [sub_zero,sub_sub_cancel] at h2
  linarith

theorem mean_account {f : Plane → ℝ} {γ : ℝ → Plane}
    (hl : Account (f ∘ γ) 0 d b) (hr : Account (turn f ∘ γ) 0 d b) :
    Account (pairMean f ∘ γ) 0 d b := by
  obtain ⟨u,hu,hl⟩ := hl
  obtain ⟨v,hv,hr⟩ := hr
  refine ⟨fun t => (u t+v t)/2,by dsimp;linarith,?_⟩
  intro s t hs hst ht
  obtain ⟨l1,l2⟩ := hl s t hs hst ht
  obtain ⟨r1,r2⟩ := hr s t hs hst ht
  simp only [Function.comp_apply,pairMean] at *
  constructor <;> linarith

end Grooves
