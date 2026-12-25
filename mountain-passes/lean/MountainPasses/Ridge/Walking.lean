import MountainPasses.Ridge.PlainArea

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal ComplexConjugate
namespace MountainPasses.Ridge

variable {n : ℕ} {i : Fin (n+1)} {j : Fin n} {k l : ℕ} {x y : ℝ} {z : ℂ}
variable {b : Fin n → ℝ}

variable {p : Fin n → ℝ}

variable {w : ℝ → ℝ} {t : ℝ} {m : Plan w b}
variable {u : Fin (n+1) → ℝ → ℝ}
open Knot

variable {A : Set ℂ} {B : Finset (Fin (n+1))}

variable {s : Mark n → ℂ}

/-- Internal vertices separating a pair of leaves in left-to-right order. -/
def between (i l : Fin (n+1)) : Set (Fin n) :=
  {j | (i.val ≤ j.val ∧ j.val < l.val) ∨ (l.val ≤ j.val ∧ j.val < i.val)}

variable {l : Fin (n+1)}

theorem has_separator (hil : i ≠ l) : (between i l).Nonempty := by
  rcases lt_or_gt_of_ne hil with h|h
  · exact ⟨⟨i.val,by omega⟩,Or.inl ⟨le_rfl,h⟩⟩
  exact ⟨⟨l.val,by omega⟩,Or.inr ⟨le_rfl,h⟩⟩

theorem lowest (p : Fin n → ℝ) (hil : i ≠ l) :
    ∃ t, IsLeast (p '' between i l) t := by
  classical
  let S := (between i l).toFinite.toFinset
  obtain ⟨j,hj⟩ := has_separator hil
  obtain ⟨k,hk,he⟩ := S.exists_min_image p ⟨j,by simpa [S] using hj⟩
  refine ⟨_,mem_image_of_mem p (show k ∈ between i l by simpa [S] using hk),?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact he j (by simpa [S] using hj)

theorem meeting (h : IsLeast (p '' between i l) t) (x : ℝ) :
    together p x i l ↔ x ≤ t := by
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := h.1
    exact he j hj
  exact fun hx j hj => hx.trans (h.2 (mem_image_of_mem _ hj))

theorem route_bound {f : ℂ → ℝ} {a c : ℂ}
    (hr : MapsTo f disc (Icc 0 1))
    (he : ∀ y ∈ Icc (0:ℝ) 1, c ∈ connectedComponentIn (MountainPasses.high f y) a ↔ y ≤ t)
    (hx : x ∈ minima f a c) : x ≤ t := by
  obtain ⟨γ,hγ,hm⟩ := hx
  have hh : x ∈ Icc (0:ℝ) 1 := by
    obtain ⟨z,hz,rfl⟩ := hm.1
    exact hr (hγ hz)
  apply (he x hh).mp
  apply (joined_component (s := MountainPasses.high f x) (z := a) (a := c) _).1
  exact ⟨γ,fun y => ⟨hγ ⟨y,rfl⟩,hm.2 (mem_image_of_mem _ ⟨y,rfl⟩)⟩⟩

/-- For this construction a path at the optimal height exists. This
uses path connectedness, independently proved for the model. -/
theorem best_route {f : ℂ → ℝ} {a c : ℂ} (hf : Continuous f)
    (hr : MapsTo f disc (Icc 0 1)) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : a ∈ MountainPasses.high f t)
    (he : ∀ y ∈ Icc (0:ℝ) 1, c ∈ connectedComponentIn (MountainPasses.high f y) a ↔ y ≤ t)
    (hc : IsPathConnected (connectedComponentIn (MountainPasses.high f t) a)) :
    IsGreatest (minima f a c) t := by
  obtain ⟨γ,hγ⟩ := hc.joinedIn a (mem_connectedComponentIn ha) c ((he t ht).mpr le_rfl)
  have hh (y) := connectedComponentIn_subset _ _ (hγ y)
  obtain ⟨v,hv⟩ := ((isCompact_range γ.continuous).image hf).exists_isLeast
    ((range_nonempty γ).image f)
  have hmin : v ∈ minima f a c := ⟨γ,range_subset_iff.mpr fun y => (hh y).1,hv⟩
  have htv : t ≤ v := by
    obtain ⟨_,⟨y,rfl⟩,rfl⟩ := hv.1
    exact (hh y).2
  exact ⟨(le_antisymm (route_bound hr he hmin) htv) ▸ hmin,fun _ => route_bound hr he⟩

namespace Assembly
variable (d : Assembly w b s u)

theorem walk (hp : p ∈ chamber b) (hs : Sites s) (hil : i ≠ l) :
    ∃ t, IsLeast (p '' between i l) t ∧
      IsGreatest (minima (d.land p) (s (.inl i)) (s (.inl l))) t ∧
      InteriorPass (d.land p) (s (.inl i)) (s (.inl l)) t := by
  obtain ⟨t,ht⟩ := lowest p hil
  have h0 : t ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨j,_,rfl⟩ := ht.1
    exact hp.1 j
  have h1 := Ioo_subset_Icc_self h0
  have hi : s (.inl i) ∈ MountainPasses.high (d.land p) t :=
    ⟨inside_subset (hs.inner _),h0.2.le.trans_eq (d.peak hp i).symm⟩
  have he := best_route (d.c1 hp).continuous (fun _ => d.range hp) h1 hi
    (c := s (.inl l)) (fun y hy => (d.read_cut hp hy i l).trans (meeting ht y)) (d.paths hp h1 hi).1
  refine ⟨t,ht,he,hs.inner _,hs.inner _,hs.inj.ne (Sum.inl_injective.ne hil),he.csSup_eq.symm,
    h0.2.trans_eq (d.peak hp i).symm,h0.2.trans_eq (d.peak hp l).symm,?_⟩
  rintro ⟨z,hz,hz'⟩
  obtain ⟨r,hr,hh⟩ := d.collar hp
  rw [mem_sphere,dist_zero_right] at hz
  rw [hh z (hr.le.trans_eq hz.symm),hz,one_pow,sub_self] at hz'
  exact h0.1.ne hz'

end Assembly
end MountainPasses.Ridge
