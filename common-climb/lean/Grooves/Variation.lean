import Grooves.Price

noncomputable section
open Set Filter Topology MeasureTheory Real TwoSummits Paired Paired.Sard
open scoped ContDiff
open Water Water.Detour Detours Climb Climb.Map
open Detours.Descent (Account)
namespace Grooves

open Landscape
namespace Sharp
variable {u v w x : ℝ → ℝ} {a b c d e q : ℝ}

/-- A clock dominating half the sum of the two total variations.
    No length restriction or monotonicity of the route is built in. -/
def Charge (u v w : ℝ → ℝ) (a b : ℝ) :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b →
    |u t - u s| + |v t - v s| ≤ 2*(w t-w s)

theorem Charge.restrict (h : Charge u v w a b) (hs : a ≤ c) (ht : d ≤ b) :
    Charge u v w c d :=
  fun s t i j k => h s t (hs.trans i) j (k.trans ht)

theorem Charge.mono (h : Charge u v w a b) :
    MonotoneOn w (Icc a b) := by
  intro s hs t ht hst
  linarith [h s t hs.1 hst ht.2,abs_nonneg (u t-u s),abs_nonneg (v t-v s)]

theorem Charge.mean (h : Charge u v w a b) (i : a ≤ c) (j : c ≤ d) (k : d ≤ b) :
    |(u d+v d)/2 - (u c+v c)/2| ≤ w d-w c := by
  have hh := h c d i j k
  rw [abs_le]
  constructor <;> linarith [le_abs_self (u d-u c),le_abs_self (v d-v c),
    neg_le_abs (u d-u c),neg_le_abs (v d-v c)]

theorem Charge.rev (h : Charge u v w a b) :
    Charge (fun t => v (b-t)) (fun t => u (b-t)) (fun t => -w (b-t)) 0 (b-a) := by
  intro s t hs hj ht
  have hh := h (b-t) (b-s) (by linarith) (by linarith) (by linarith)
  rw [abs_sub_comm (u (b-s)),abs_sub_comm (v (b-s))] at hh
  linarith

theorem payment {f g : Plane → ℝ} {N : Ruler} (hf : Admissible f) (hg : Admissible g)
    {T : Journey N P Q d}
    (hu : Account (f ∘ T.go) 0 d b) (hv : Account (g ∘ T.go) 0 d b) :
    ∃ w, Charge (f ∘ T.go) (g ∘ T.go) w 0 d ∧ w d-w 0 ≤ 2*b := by
  obtain ⟨w,hw,h₁⟩ := hu
  obtain ⟨z,hz,h₂⟩ := hv
  refine ⟨fun t => w t + z t + ((f ∘ T.go) t+(g ∘ T.go) t)/2,?_,?_⟩
  · intro s t hi hj hk
    obtain ⟨p,q⟩ := h₁ s t hi hj hk
    obtain ⟨r,l⟩ := h₂ s t hi hj hk
    have hA : |(f ∘ T.go) t-(f ∘ T.go) s| ≤ 2*(w t-w s)+(f ∘ T.go) t-(f ∘ T.go) s := by
      rw [abs_le];constructor <;> linarith
    have hB : |(g ∘ T.go) t-(g ∘ T.go) s| ≤ 2*(z t-z s)+(g ∘ T.go) t-(g ∘ T.go) s := by
      rw [abs_le];constructor <;> linarith
    linarith
  simp only [Function.comp_apply,T.start,T.stop,P,Q,hf.left,hf.right,hg.left,hg.right]
  linarith

/-- Select a subinterval crossing a prescribed slice with no side exits. -/
theorem strip_cross (hx : Continuous x) (hab : a ≤ b)
    (h1 : x a ≤ c) (h2 : c ≤ d) (h3 : d ≤ x b) :
    ∃ s t, a ≤ s ∧ s ≤ t ∧ t ≤ b ∧ x s = c ∧ x t = d ∧ MapsTo x (Icc s t) (Icc c d) := by
  have hh (l r z : ℝ) : IsCompact {t ∈ Icc l r | x t = z} :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_eq hx.continuousOn continuousOn_const) (fun _ h => h.1)
  obtain ⟨t,⟨ht,et⟩,hp⟩ := (hh a b d).exists_isLeast
    (intermediate_value_Icc hab hx.continuousOn (show d ∈ Icc (x a) (x b) from ⟨h1.trans h2,h3⟩))
  obtain ⟨s,⟨hs,es⟩,hh'⟩ := (hh a t c).exists_isGreatest
    (intermediate_value_Icc ht.1 hx.continuousOn (show c ∈ Icc (x a) (x t) from
      ⟨h1,h2.trans_eq et.symm⟩))
  refine ⟨s,t,hs.1,hs.2,ht.2,es,et,?_⟩
  intro y hy
  constructor
  · by_contra! hl
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc hy.2 hx.continuousOn
      (show c ∈ Icc (x y) (x t) from ⟨hl.le,h2.trans_eq et.symm⟩)
    have iz : z ≤ s := hh' ⟨⟨(hs.1.trans hy.1).trans hz.1,hz.2⟩,ez⟩
    have e : y = z := le_antisymm hz.1 (iz.trans hy.1)
    exact hl.ne (e ▸ ez)
  by_contra! hl
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc (hs.1.trans hy.1) hx.continuousOn
    (show d ∈ Icc (x a) (x y) from ⟨h1.trans h2,hl.le⟩)
  have iz : t ≤ z := hp ⟨⟨hz.1,(hz.2.trans hy.2).trans ht.2⟩,ez⟩
  have e : z = y := le_antisymm hz.2 (hy.2.trans iz)
  exact hl.ne' (e ▸ ez)

/-- Charge successive disjoint slices. The actual times are chosen by the walk. -/
theorem slices {n : ℕ} (hx : Continuous x) (hab : a ≤ b) (hw : MonotoneOn w (Icc a b))
    (r K : ℕ → ℝ) (hi : x a ≤ r 0) (hf : r n ≤ x b)
    (ho : ∀ i < n, r i ≤ r (i+1))
    (hp : ∀ i < n, ∀ s t, a ≤ s → s ≤ t → t ≤ b → x s = r i → x t = r (i+1) →
      K (i+1)-K i ≤ w t-w s) : K n-K 0 ≤ w b-w a := by
  have hle : MonotoneOn r (Icc 0 n) := by
    intro i hi j hj hij
    have hjn := hj.2
    clear hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ho j (by omega))
  have hit (i : ℕ) (hu : i ≤ n) : ∃ t ∈ Icc a b, x t = r i ∧ K i-K 0 ≤ w t-w a := by
    have hub := (hle ⟨Nat.zero_le _,hu⟩ ⟨Nat.zero_le _,le_rfl⟩ hu).trans hf
    induction i with
    | zero =>
      obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hab hx.continuousOn
        (show r 0 ∈ Icc (x a) (x b) from ⟨hi,hub⟩)
      exact ⟨t,ht,eq,by linarith [hw ⟨le_rfl,hab⟩ ht ht.1]⟩
    | succ i ih =>
      obtain ⟨s,hs,es,h⟩ := ih (by omega) ((ho i hu).trans hub)
      obtain ⟨t,ht,et⟩ := intermediate_value_Icc hs.2 hx.continuousOn
        (show r (i+1) ∈ Icc (x s) (x b) from ⟨es.trans_le (ho i hu),hub⟩)
      exact ⟨t,⟨hs.1.trans ht.1,ht.2⟩,et,by linarith [hp i hu s t hs.1 ht.1 ht.2 es et]⟩
  obtain ⟨t,ht,_,h⟩ := hit n le_rfl
  linarith [hw ht ⟨hab,le_rfl⟩ ht.2]

end Sharp
end Grooves
