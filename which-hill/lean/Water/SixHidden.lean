import Water.MeasureLine

noncomputable section
open Set Real Filter Topology MeasureTheory TwoSummits
open scoped ContDiff ENNReal
namespace Water.LocalView
open Paired Paired.Sard

open Last SixCases
open Thread (finiteAt)
open Together (both)

local notation "S" => Real.smoothTransition
variable {u v x y z : ℝ}

variable {a b c d r t : ℝ}


/-! The reference is independent of the measurements, their number,
the accuracy requested on the whole field, and the desired answers. -/

def reference := landscape 99
def faithful (f : Plane → ℝ) : Prop :=
  Admissible f ∧ link f 400 ∧ bestPass f = 400 ∧ same f reference

theorem keeps (hr : 0 < r) (u : ℝ) : faithful (narrow r u) := by
  obtain ⟨U,_,h,_,_⟩ := ridge hr u
  obtain ⟨V,hv⟩ := model 99
  rw [faithful,reference,h,hv]
  exact ⟨U.actual,U.fixed_pass.1,U.fixed_pass.2,U.records V⟩

theorem centre_value (r : ℝ) : narrow r 99 = reference := by
  funext p
  simp only [narrow,reference,tune,sub_self,zero_mul,add_zero]

theorem identical (hr : 0 < r) (u : ℝ) (C F D J : Prop) :
    answers (narrow r u) C F D J ↔ answers (landscape u) C F D J := by
  obtain ⟨U,V,h,k,he⟩ := ridge hr u
  rw [h,k]
  exact agree he C F D J

theorem six_again (hr : 0 < r) (C F D J : Prop) :
    possible C F D J ↔ ∃ u ∈ Icc (97:ℝ) 100, answers (narrow r u) C F D J := by
  rw [exhaustive]
  exact exists_congr fun u => and_congr_right fun _ => (identical hr u C F D J).symm

theorem any_lines (A : Finset ℝ) (hd : 0 < d) :
    ∃ H : ℝ → Plane → ℝ, H 99 = reference ∧
      ContDiff ℝ ∞ (fun p : ℝ × Plane => H p.1 p.2) ∧
      (∀ u, faithful (H u) ∧ (∀ x ∈ A, transect (H u) reference x) ∧
        ∀ p, |H u p-reference p| < d) ∧
      ∀ C F D J : Prop, possible C F D J ↔
        ∃ u ∈ Icc (97:ℝ) 100, answers (H u) C F D J := by
  obtain ⟨r,hr,_,h⟩ := as_close A hd
  exact ⟨narrow r,centre_value _,smooth _,fun u => ⟨keeps hr u,h u⟩,six_again hr⟩

theorem any_points (A : Finset Plane) (hd : 0 < d) (C F D J : Prop) :
    possible C F D J ↔ ∃ f, faithful f ∧
      (∀ p ∈ A, f p = reference p ∧
        ∀ n, iteratedFDeriv ℝ n f p = iteratedFDeriv ℝ n reference p) ∧
      (∀ p, |f p-reference p| < d) ∧ answers f C F D J := by
  classical
  refine ⟨fun h => ?_,fun ⟨_,hf,_,_,ha⟩ => necessary hf.1 ha⟩
  obtain ⟨H,_,_,ht,ha⟩ := any_lines (A.image Prod.fst) hd
  obtain ⟨u,_,he⟩ := (ha C F D J).mp h
  exact ⟨H u,(ht u).1,fun p hp =>
    (ht u).2.1 p.1 (Finset.mem_image_of_mem _ hp) p.2,(ht u).2.2,he⟩

end Water.LocalView
