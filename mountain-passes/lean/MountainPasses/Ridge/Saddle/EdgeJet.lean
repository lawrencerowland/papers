import MountainPasses.Ridge.Saddle.Zoom

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff
namespace MountainPasses.Ridge.Sector

variable {v t h : ℝ} {f : ℝ → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  {a b : ι → ℝ} {u d : ι → E → ℝ}

theorem split_edge {x y : ℝ} (g : FiniteScale f) (hh : 0 < h)
    (ht : t ∈ Icc (0:ℝ) 1) (he : (stretch f h t)^4 = edge f h t / A f (h/tau t)) :
    (stretch f h t * seam y)^4 / (A f (h*x/tau y) / A f (h/tau t)) +
      (1 - seam y^4) * (edge f h t / B f h) / (B f (h*x)/B f h) =
    edge f h t / edge f (h*x) y := by
  have hA := g.A_gauge.pos (div_pos hh (tau_pos (by linarith [ht.1] : -8 < t)))
  have hB := g.B_gauge.pos hh
  rw [mul_pow,he]
  conv_rhs => rhs; unfold edge
  rw [div_inv_eq_mul,mul_add]
  congr 1 <;> simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] <;> field_simp

theorem zoom_A (g : FiniteScale f) (hu : Zoom a u) (hb : ∀ i, 0 < b i)
    (hd : BoundedJets d) (hd0 : ∀ i, d i 0 = 1) :
    BoundedJets (fun i y => A f (b i*d i y/tau (u i y)) / A f (b i/tau (u i 0))) := by
  have ht (i) : 0 < tau (u i 0) := tau_pos (by linarith [(hu.base i).1])
  have hh (i) : 0 < b i/tau (u i 0) := div_pos (hb i) (ht i)
  have he (i) : tau (u i 0)/tau (u i 0) = 1 := div_self (ht i).ne'
  have H := hd.div hu.tau_ratio he
  apply (H.gauge g.A_gauge hh (fun i => by rw [he,hd0,div_one])).congr
  intro i
  filter_upwards with y
  have hm := ht i
  congr 2
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

theorem zoom_edge (g : FiniteScale f) (hu : Zoom a u) (hb : ∀ i, 0 < b i)
    (hd : BoundedJets d) (hd0 : ∀ i, d i 0 = 1)
    (hs : ∀ i, edge f (b i) (u i 0) * a i ^ 4 ≤ A f (b i)) :
    BoundedJets (fun i y => edge f (b i*d i y) (u i y) / edge f (b i) (u i 0)) := by
  have hp (i) := stretch_control g (hb i) (hu.base i) (hs i)
  have he (i) := edge_pos g (hb i) (show -8 < u i 0 by linarith [(hu.base i).1])
  have hL := hu.scale seam_sm (b := fun i => stretch f (b i) (u i 0))
    (fun i => (hp i).1.le) (fun i => (hp i).2.1) (fun i => (hp i).2.2.1)
  have ha := zoom_A g hu hb hd hd0
  have hA0 (i) : A f (b i*d i 0/tau (u i 0)) / A f (b i/tau (u i 0)) = 1 := by
    rw [hd0,mul_one]
    exact div_self (g.A_gauge.pos (div_pos (hb i)
      (tau_pos (by linarith [(hu.base i).1])))).ne'
  have hB0 (i) : B f (b i*d i 0) / B f (b i) = 1 := by
    rw [hd0,mul_one]
    exact div_self (g.B_gauge.pos (hb i)).ne'
  have hh := realBound (E := E) (x := fun i => edge f (b i) (u i 0) / B f (b i))
    (C := 1) (fun i => ⟨(div_pos (he i) (g.B_gauge.pos (hb i))).le,
      (div_le_one (g.B_gauge.pos (hb i))).mpr (edge_range g (hb i) (hu.base i).1).2⟩)
  have hM := ((BoundedJets.number (1:ℝ)).sub ((hu.jets.apply seam_sm).pow 4)).mul hh
  have H : BoundedJets (fun i y => edge f (b i) (u i 0) / edge f (b i*d i y) (u i y)) := by
    apply (((hL.pow 4).div ha hA0).add (hM.div (hd.gauge g.B_gauge hb hd0) hB0)).congr
    intro i
    filter_upwards with y
    exact (split_edge g (hb i) (hu.base i) (hp i).2.2.2).symm
  apply (H.inv (fun i => by rw [hd0,mul_one,div_self (he i).ne'])).congr
  intro i
  filter_upwards with y
  rw [inv_div]

variable {s : ι → ℝ}

theorem central' (hv : v ≤ 15/16) :
    Q f h v = B f h + ramp v*(B f h-edge f h (travel v)) := by
  rw [Q,edge_done (show 1/16 ≤ 1-v by linarith)]

theorem zoom_Q_inner (g : FiniteScale f) (hu : Zoom a u) (hb : ∀ i, 0 < b i)
    (hd : BoundedJets d) (hd0 : ∀ i, d i 0 = 1) (hs : ∀ i, s i * a i ^ 4 = A f (b i))
    (hq : ∀ i, Q f (b i) (u i 0) = s i) (hv : ∀ i, u i 0 ≤ 7/8) :
    BoundedJets (fun i y => Q f (b i*d i y) (u i y) / s i) := by
  have hl (i) := (edge_range g (hb i) (travel_nn (u i 0))).2
  have hl' (i) : B f (b i) ≤ s i := by
    rw [← hq,central' (show u i 0 ≤ 15/16 by linarith [hv i])]
    exact le_add_of_nonneg_right (mul_nonneg (ramp_range _).1 (sub_nonneg.mpr (hl i)))
  have hbp (i) := g.B_gauge.pos (hb i)
  have hep (i) := edge_pos g (hb i) (show -8 < travel (u i 0) by linarith [travel_nn (u i 0)])
  have hsp (i) := (hbp i).trans_le (hl' i)
  have h0 := realBound (E := E) (x := fun i => B f (b i) / s i) (C := 1)
    (fun i => ⟨(div_pos (hbp i) (hsp i)).le,(div_le_one (hsp i)).mpr (hl' i)⟩)
  have h1 := realBound (E := E) (x := fun i => edge f (b i) (travel (u i 0)) / s i) (C := 1)
    (fun i => ⟨(div_pos (hep i) (hsp i)).le,(div_le_one (hsp i)).mpr ((hl i).trans (hl' i))⟩)
  have e := zoom_edge g hu.travelled hb hd hd0 (fun i =>
    (mul_le_mul_of_nonneg_right ((hl i).trans (hl' i)) (by positivity : 0 ≤ a i^4)).trans_eq (hs i))
  have r := hu.jets.apply ramp_sm
  have m := (hd.gauge g.B_gauge hb hd0).mul h0
  apply (m.add (r.mul (m.sub (e.mul h1)))).congr
  intro i
  filter_upwards [(hu.jets.point i).continuousAt.preimage_mem_nhds
    (gt_mem_nhds (show u i 0 < 15/16 by linarith [hv i]))] with y hy
  rw [central' (le_of_lt hy)]
  have hpx := hbp i
  have hpe := hep i
  field_simp

theorem zoom_Q (g : FiniteScale f) (hu : Zoom a u) (hb : ∀ i, 0 < b i)
    (hd : BoundedJets d) (hd0 : ∀ i, d i 0 = 1) (hs : ∀ i, s i * a i ^ 4 = A f (b i))
    (hq : ∀ i, Q f (b i) (u i 0) = s i) :
    BoundedJets (fun i y => Q f (b i*d i y) (u i y) / s i) := by
  apply BoundedJets.join (P := fun i => u i 0 ≤ 7/8)
  · exact zoom_Q_inner g (hu.reindex Subtype.val) (fun i => hb i.val)
      (hd.reindex Subtype.val) (fun i => hd0 i.val) (fun i => hs i.val)
      (fun i => hq i.val) (fun i => i.property)
  let k : {i // ¬u i 0 ≤ 7/8} → ι := Subtype.val
  have hh (i) : 3/4 < u (k i) 0 := by linarith [show ¬u (k i) 0 ≤ 7/8 from i.property]
  have he (i) : edge f (b (k i)) (1-u (k i) 0) = s (k i) :=
    (zero_middle (hh i).le).symm.trans (hq _)
  apply (zoom_edge g (hu.complement.reindex k) (fun i => hb (k i))
    (hd.reindex k) (fun i => hd0 (k i)) (fun i => by rw [he]; exact (hs _).le)).congr
  intro i
  filter_upwards [(hu.jets.point (k i)).continuousAt.preimage_mem_nhds (lt_mem_nhds (hh i))] with y hy
  rw [he,zero_middle (le_of_lt hy)]

end MountainPasses.Ridge.Sector
