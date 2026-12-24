import Paired.SardTaylor
import Paired.DigitCover

/-! §8. A smooth height on the square has a set of critical values
of upper box dimension zero. We apply the polynomial estimates to
the squared length of the gradient, with a small barrier at the edge
of each rescaled patch. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Paired.Sard

variable {f : Plane → ℝ} {p : Plane} {n : ℕ} {h : ℝ}

theorem rim_power {z : Plane} (hz : z ∈ frame) (he : z ∉ inner) (n : ℕ) :
    16 ≤ z.1^(2*n+2+2) + z.2^(2*n+2+2) := by
  have hd : Even (2*n+2+2) := ⟨n+2,by omega⟩
  rw [← hd.pow_abs z.1,← hd.pow_abs z.2]
  have hp (t : ℝ) (ht : |t| = 2) : 16 ≤ |t|^(2*n+2+2) := by
    rw [ht, show (16:ℝ) = 2^4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : |z.1| ≤ 2 := abs_le.mpr ⟨hz.1.1,hz.2.1⟩
  have h2 : |z.2| ≤ 2 := abs_le.mpr ⟨hz.1.2,hz.2.2⟩
  rcases h1.eq_or_lt with u|u
  · exact (hp _ u).trans (le_add_of_nonneg_right (by positivity))
  rcases h2.eq_or_lt with v|v
  · exact (hp _ v).trans (le_add_of_nonneg_left (by positivity))
  exact (he ⟨abs_lt.mp u,abs_lt.mp v⟩).elim

theorem scaled_norm (hf : ContDiff ℝ ∞ f) (p z : Plane) (hh : 0 < h) :
    ‖fderiv ℝ (fun w => f (p+h • w)) z‖ = h * ‖fderiv ℝ f (p+h • z)‖ := by
  have hd : HasFDerivAt (fun w => p+h • w) (h • ContinuousLinearMap.id ℝ Plane) z :=
    ((hasFDerivAt_id z).const_smul h).const_add p
  have he := ((hf.differentiable (by simp)) (p+h • z)).hasFDerivAt.comp z hd
  rw [ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id] at he
  rw [show fderiv ℝ (fun w => f (p+h • w)) z = _ from he.fderiv,norm_smul,
    Real.norm_eq_abs,abs_of_pos hh]

theorem patch (hf : ContDiff ℝ ∞ f) {P : Plane → ℝ} {L : ℝ}
    (hh : h ∈ Ioc (0:ℝ) 1) (hL : 0 < L) (hP : Degree (2*n) P)
    (ha : ∀ z ∈ frame, |energy f (p+h • z) - P z| ≤ L^2) :
    ∃ A : Finset ℝ, A.card ≤ 6*(2*n+2+2)^2 ∧
    ∀ z : Plane, ‖z‖ ≤ 1 → fderiv ℝ f (p+h • z) = 0 →
      ∃ a ∈ A, dist (f (p+h • z)) a ≤ 600*L := by
  let Q := fun z => P z - 4*L^2
  let G := perturbed Q (L^2) (2*n+2)
  have hd : Degree (2*n+2) Q := (hP.up (by omega)).sub (Degree.const _)
  have he : Curve G ((2*n+2+2)^2) := by
    obtain ⟨hc,hx,hy,hv⟩ := curve_cert hd (by positivity : 0 < L^2)
    refine ⟨hc,?_,hx,hy,hv⟩
    intro z hz hout
    have h0 : 0 ≤ energy f (p+h • z) := by unfold energy; positivity
    unfold G perturbed Q
    nlinarith [(abs_le.mp (ha z hz)).2,mul_le_mul_of_nonneg_left (rim_power hz hout n)
      (sq_nonneg L)]
  let F := fun z => f (p+h • z)
  have hF : ContDiff ℝ ∞ F := hf.comp (show ContDiff ℝ ∞ (fun z => p+h • z) by fun_prop)
  have hb (z : Plane) (hz : z ∈ frame) (hg : G z ≤ 0) : ‖fderiv ℝ F z‖ ≤ 6*L := by
    rw [show F = _ from rfl, scaled_norm hf p z hh.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) hh.2).trans
    apply action_bound _ _ hL
    have hq : Even (2*n+2+2) := ⟨n+2,by omega⟩
    unfold G perturbed Q at hg
    have hl := mul_nonneg (sq_nonneg L) (add_nonneg (hq.pow_nonneg z.1) (hq.pow_nonneg z.2))
    linarith [(abs_le.mp (ha z hz)).2]
  obtain ⟨A,hA,hc⟩ := he.valleys (fun z _ => hF.differentiable (by simp) z)
    ((hF.fderiv_right (m := ∞) (by simp)).continuous.continuousOn)
    (by positivity : 0 < 6*L) hb
  refine ⟨A,hA,?_⟩
  intro z hz hg
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hz
  have h₁ := abs_le.mp hz.1
  have h₂ := abs_le.mp hz.2
  have hfr : z ∈ frame := ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have h0 : energy f (p+h • z) = 0 := by simp [energy,dx,dy,hg]
  have hgz : G z < 0 := by
    have hq : Even (2*n+2+2) := ⟨n+2,by omega⟩
    have hw : z.1^(2*n+2+2) + z.2^(2*n+2+2) ≤ 1 + 1 := by
      rw [← hq.pow_abs z.1,← hq.pow_abs z.2]
      exact add_le_add (pow_le_one₀ (abs_nonneg _) hz.1) (pow_le_one₀ (abs_nonneg _) hz.2)
    unfold G perturbed Q
    nlinarith [(abs_le.mp (ha z hfr)).1,mul_le_mul_of_nonneg_left hw (sq_nonneg L)]
  obtain ⟨a,h₁,h₂⟩ := hc z hfr hgz
  exact ⟨a,h₁,h₂.trans (by linarith)⟩

theorem patches (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ frame, ∀ h ∈ Ioc (0:ℝ) 1,
    ∃ A : Finset ℝ, A.card ≤ 6*(2*n+2+2)^2 ∧
    ∀ x, dist x p ≤ h → fderiv ℝ f x = 0 → ∃ a ∈ A, dist (f x) a ≤ C*h^n := by
  obtain ⟨C,hC,hc⟩ := approximate (2*n) (smooth_energy hf)
  refine ⟨600*C,by linarith,?_⟩
  intro p hp h hh
  obtain ⟨P,hP,hp'⟩ := hc p hp h hh
  have h0 := hh.1
  have hC' : 0 < C := by linarith
  have hh' (z : Plane) (hz : z ∈ frame) : |energy f (p+h • z) - P z| ≤ (C*h^n)^2 := by
    apply (hp' z hz).trans
    rw [mul_pow,mul_comm 2 n,pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  obtain ⟨A,hA,ha⟩ := patch hf hh (by positivity : 0 < C*h^n) hP hh'
  refine ⟨A,hA,?_⟩
  intro x hx hg
  let z := h⁻¹ • (x-p)
  have he : p + h • z = x := by unfold z; rw [smul_inv_smul₀ h0.ne',add_sub_cancel]
  have hz : ‖z‖ ≤ 1 := by
    rw [dist_eq_norm] at hx
    rw [show z = _ from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos h0,
      inv_mul_le_iff₀ h0,mul_one]
    exact hx
  rw [mul_assoc]
  simpa only [he] using (ha z hz (by rwa [he]))

open scoped Classical

def centres (N : ℕ) := ((mesh (4*N)) ×ˢ (mesh (4*N))).filter (fun p => p ∈ frame)

theorem grid {N : ℕ} (hN : 0 < N) :
    (centres N).card ≤ 25*N^2 ∧ ∀ p ∈ frame, ∃ q ∈ centres N, dist p q ≤ 1/(N:ℝ) := by
  have h4 : 0 < 4*N := by omega
  constructor
  · apply Finset.card_filter_le .. |>.trans
    rw [Finset.card_product]
    have hh : (mesh (4*N)).card ≤ 5*N := (mesh_count _).trans (by omega)
    exact (Nat.mul_le_mul hh hh).trans (by apply le_of_eq; ring)
  have hi (x : ℝ) (hx : x ∈ Icc (-2:ℝ) 2) :
      ∃ a ∈ mesh (4*N), a ∈ Icc (-2:ℝ) 2 ∧ dist x a ≤ 1/(N:ℝ) := by
    obtain ⟨a,ha,b,_,hab,hb⟩ := mesh_cell hx h4
    have ha' := ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha'
    refine ⟨_,ha,⟨le_add_of_nonneg_right (by positivity),hab.1.trans hx.2⟩,?_⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab.1)]
    apply (sub_le_sub_right hab.2 _).trans
    exact hb.trans (le_of_eq (by push_cast; ring))
  intro p hp
  obtain ⟨x,hx,hx',hdx⟩ := hi p.1 ⟨hp.1.1,hp.2.1⟩
  obtain ⟨y,hy,hy',hdy⟩ := hi p.2 ⟨hp.1.2,hp.2.2⟩
  exact ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,
    ⟨hx'.1,hy'.1⟩,hx'.2,hy'.2⟩,by rw [Prod.dist_eq]; exact max_le hdx hdy⟩

theorem choose_scale {r C : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hC : 1 < C)
    (hn : 1 ≤ n) :
    ∃ N : ℕ, 0 < N ∧ C ≤ r*(N:ℝ)^n ∧ r*(N:ℝ)^n ≤ C*2^n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C/r)
  have hm' : 1 < (m:ℝ) := lt_trans ((lt_div_iff₀ hr).mpr (by linarith)) hm
  have he : ∃ i : ℕ, C ≤ r*(i:ℝ)^n := by
    have hu : (m:ℝ) ≤ (m:ℝ)^n := by
      simpa using pow_le_pow_right₀ hm'.le hn
    exact ⟨m,by linarith [(div_lt_iff₀ hr).mp hm,mul_le_mul_of_nonneg_left hu hr.le]⟩
  have h := Nat.find_spec he
  let N := Nat.find he
  change C ≤ r*(N:ℝ)^n at h
  have hN : 2 ≤ N := by
    by_contra! hx
    have ht : (N:ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
    linarith [mul_le_one₀ hr' (by positivity) (pow_le_one₀ (by positivity) ht (n := n))]
  have hlow : r*((↑(N-1)):ℝ)^n < C :=
    lt_of_not_ge (Nat.find_min he (show N-1 < N by omega))
  have hm : (N:ℝ) ≤ ↑(N-1)*2 := by
    exact_mod_cast (show N ≤ (N-1)*2 by omega)
  refine ⟨N,by omega,h,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hr.le).trans
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlow.le (by positivity)

/-- The box condition for all critical values, including boundary points.
No nondegeneracy, finiteness or isolation is assumed. -/
theorem critical_values (hf : ContDiff ℝ ∞ f) :
    BoxZero (f '' {x ∈ frame | fderiv ℝ f x = 0}) := by
  classical
  intro k
  let n := 2*k+1
  obtain ⟨C,hC,hc⟩ := patches hf n
  let B := 6*(2*n+2+2)^2
  refine ⟨((25:ℝ)*B)^k * (2*C*2^n),?_⟩
  intro r hr hr'
  obtain ⟨N,hN,hn₁,hn₂⟩ := choose_scale hr hr' (show 1 < 2*C by linarith)
    (show 1 ≤ n by unfold n; omega)
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hh : 1/(N:ℝ) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,by rw [div_le_iff₀ hNp,one_mul];exact hN'⟩
  choose! A hA ha using (fun p hp => hc p hp _ hh)
  let D := (centres N).biUnion A
  have hD : D.card ≤ 25*N^2*B := by
    apply Finset.card_biUnion_le.trans
    have hb (i : Plane) (hi : i ∈ centres N) : (A i).card ≤ B :=
      hA i (Finset.mem_filter.mp hi).2
    exact (Finset.sum_le_card_nsmul _ _ _ hb).trans
      (by simpa using Nat.mul_le_mul_right B (grid hN).1)
  refine ⟨D.image (fun x => x-r/2),?_,?_⟩
  · have ht : ((D.image (fun x => x-r/2)).card : ℝ) ≤ 25*(N:ℝ)^2*B := by
      exact_mod_cast Finset.card_image_le.trans hD
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht k) hr.le).trans
    rw [mul_right_comm (25:ℝ),mul_pow ((25:ℝ)*B),← pow_mul,mul_assoc,
      mul_comm ((N:ℝ)^(2*k))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN' (by omega : 2*k ≤ n)) hr.le).trans hn₂
  rintro _ ⟨x,⟨hx,hg⟩,rfl⟩
  obtain ⟨p,hp,hx'⟩ := (grid hN).2 x hx
  obtain ⟨a,hA,had⟩ := ha _ (Finset.mem_filter.mp hp).2 x hx' hg
  have hd : C*(1/(N:ℝ))^n ≤ r/2 := by
    rw [div_pow,one_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq] at had
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hA⟩),?_⟩
  constructor <;> linarith [(abs_le.mp had).1,(abs_le.mp had).2]

end Paired.Sard
