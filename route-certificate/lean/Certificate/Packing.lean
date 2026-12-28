import Certificate.Extent

noncomputable section
open Set TwoSummits Paired Paired.Sard Water Water.Detour Detours Climb.Map
open MeasureTheory
open scoped ENNReal
namespace Route
namespace Bands

variable {F : Menu} {f h : Plane → ℝ} {N : Ruler} {x y : Pair} {shop : Shop}
variable {a b c d m q α L M R r : ℝ} {i j k t : ℕ}

/-- A finite measured table. Durations decrease by r>R as climbs increase.
The climb intervals may meet at an endpoint but have disjoint interiors. -/
def climb (α M : ℝ) (i : ℕ) := 400+2*α*M*((i:ℝ)+1)

def option (α M r : ℝ) (i : ℕ) : Pair := (reach M r i,climb α M i)

def listMenu (α M r : ℝ) (k : ℕ) : Menu := option α M r '' Iic k

def doubt (α M r : ℝ) (i : ℕ) :=
  Ico (climb α M i-α*reach M r i) (climb α M i+α*reach M r i)

theorem separation (ha : 0 < α) (hM : 0 < M) (hr : 1 < r) (h : i < j) :
    climb α M i+α*reach M r i ≤ climb α M j-α*reach M r j := by
  have he : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  have hu (i : ℕ) : reach M r i ≤ M :=
    ((decreasing hM hr).antitone (Nat.zero_le i)).trans_eq (start M r)
  unfold climb
  linarith [mul_le_mul_of_nonneg_left he (mul_pos ha hM).le,
    mul_le_mul_of_nonneg_left (hu i) ha.le,mul_le_mul_of_nonneg_left (hu j) ha.le]

theorem options (ha : 0 < α) (hM : 0 < M) (hr : 1 < r) (hm : m*r^k ≤ M) :
    (listMenu α M r k).Finite ∧ (listMenu α M r k).Nonempty ∧
      ∀ x ∈ listMenu α M r k, m ≤ x.1 ∧ x.1 ≤ M ∧ 400 ≤ x.2-α*x.1 := by
  refine ⟨(finite_Iic k).image _,⟨_,mem_image_of_mem _ (Nat.zero_le k : 0 ∈ Iic k)⟩,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  have hu := ((decreasing hM hr).antitone (Nat.zero_le i)).trans_eq (start M r)
  refine ⟨((le_div_iff₀ (pow_pos (by linarith : 0 < r) k)).mpr hm).trans
    ((decreasing hM hr).antitone hi),hu,?_⟩
  change 400 ≤ climb α M i-α*reach M r i
  unfold climb
  linarith [mul_le_mul_of_nonneg_left hu ha.le,mul_pos ha hM,
    mul_nonneg (mul_pos ha hM).le (Nat.cast_nonneg (α:=ℝ) i)]

theorem no_answer (ha : 0 < α) (hM : 0 < M) (hr : 1 < R) (hr' : R < r)
    (hi : i < k) (hb : b ∈ doubt α M r (i+1)) :
    b ∈ impossible (listMenu α M r k) α M R := by
  have hp := hr.trans hr'
  have hz : 0 < r := by linarith
  have opt (j) (h : j ≤ k) : option α M r j ∈ listMenu α M r k := ⟨_,h,rfl⟩
  have hsafe : Safe b α (option α M r 0) :=
    (separation ha hM hp (Nat.succ_pos i)).trans hb.1
  refine ⟨⟨_,opt 0 (Nat.zero_le _),(start _ _).le,hsafe⟩,?_⟩
  rintro ⟨x,⟨j,hj,rfl⟩,hs,he⟩
  have hy : Possible b α (option α M r (i+1)) := sub_le_iff_le_add.mp hb.1
  have hl : reach M r j ≤ R*reach M r (i+1) := he _ (opt _ hi) hy
  have hcost : climb α M j+α*reach M r j ≤ b := hs
  have late : j ≤ i := by
    by_contra! hh
    rcases (show i+1 ≤ j from hh).eq_or_lt with e|e
    · subst j; exact (not_le.mpr hb.2) hcost
    have hu := separation ha hM hp e
    linarith [hb.2,mul_pos ha (reach_pos hM hz j)]
  have ht := (decreasing hM hp).antitone late
  exact (not_le.mpr (mul_lt_mul_of_pos_right hr' (reach_pos hM hz (i+1))))
    (hl.trans' (le_trans (spacing M hz i).symm.le ht))

theorem width_doubt (ha : 0 < α) (hM : 0 < M) (hr : 1 < r) (k : ℕ) :
    volume.real (⋃ i ∈ Finset.range k, doubt α M r (i+1)) = 2*α*total M r k := by
  have disj (i j) (h : i < j) : Disjoint (doubt α M r (i+1)) (doubt α M r (j+1)) := by
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    exact (not_le.mpr hx.2) ((separation ha hM hr (Nat.succ_lt_succ h)).trans hy.1)
  have hh : Set.PairwiseDisjoint (↑(Finset.range k)) (fun i => doubt α M r (i+1)) := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with he|he
    · exact disj _ _ he
    exact (disj _ _ he).symm
  rw [measureReal_biUnion_finset hh (fun _ _ => measurableSet_Ico)
    (fun _ _ => by rw [doubt,Real.volume_Ico];exact ENNReal.ofReal_ne_top),
    total,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h := mul_pos ha (reach_pos hM (by linarith : 0 < r) (j+1))
  rw [doubt,Real.volume_real_Ico_of_le (by linarith)]
  ring

end Bands
end Route
