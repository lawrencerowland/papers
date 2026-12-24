import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! A quantitative critical-value argument for §8. We need only a special
polynomial intersection bound. Two monic power relations reduce the span
of all evaluations to d² monomials. Interpolation proves that this span
has dimension equal to the number of evaluation points. -/
noncomputable section
open Set
namespace Paired.Sard

abbrev Plane := ℝ × ℝ

def mon (i j : ℕ) (p : Plane) : ℝ := p.1^i * p.2^j

inductive Degree (n : ℕ) : (Plane → ℝ) → Prop
  | basis (i j : ℕ) (h : i+j ≤ n) : Degree n (mon i j)
  | add {f g} (hf : Degree n f) (hg : Degree n g) : Degree n (fun p => f p + g p)
  | scale (c : ℝ) {f} (hf : Degree n f) : Degree n (fun p => c * f p)

variable {n m d : ℕ} {f g : Plane → ℝ}

theorem Degree.up (hf : Degree n f) (h : n ≤ m) : Degree m f := by
  induction hf with
  | basis i j hij => exact .basis _ _ (hij.trans h)
  | add _ _ ih ik => exact ih.add ik
  | scale a _ ih => exact ih.scale a

theorem Degree.const (c : ℝ) : Degree n (fun _ => c) := by
  simpa [mon] using (Degree.basis 0 0 (Nat.zero_le n)).scale c

theorem Degree.sub (hf : Degree n f) (hg : Degree n g) : Degree n (fun p => f p - g p) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem Degree.fst : Degree 1 Prod.fst := by
  convert Degree.basis 1 0 le_rfl using 1
  ext p
  simp [mon]

theorem Degree.snd : Degree 1 Prod.snd := by
  convert Degree.basis 0 1 le_rfl using 1
  ext p
  simp [mon]

theorem Degree.mul (hf : Degree n f) (hg : Degree m g) :
    Degree (n+m) (fun p => f p * g p) := by
  induction hf with
  | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | scale c _ ih => simpa only [mul_assoc] using ih.scale c
  | basis i j hij =>
    induction hg with
    | add _ _ ih ik => simpa only [mul_add] using ih.add ik
    | scale c _ ih => simpa only [mul_left_comm (mon i j _) c] using ih.scale c
    | basis k l hkl =>
      convert Degree.basis (i+k) (j+l) (show i+k+(j+l) ≤ n+m by omega) using 1
      funext p
      simp only [mon,pow_add]
      ring

theorem Degree.prod {ι : Type} (T : Finset ι) {q : ι → Plane → ℝ}
    (h : ∀ i ∈ T, Degree n (q i)) :
    Degree (T.card * n) (fun p => ∏ i ∈ T, q i p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Degree.const (n := 0) 1)
  | @insert a T ha ih =>
    simp only [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,add_mul,one_mul,
      add_comm (T.card * n)]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Degree.continuous (hf : Degree n f) : Continuous f := by
  induction hf with
  | basis i j _ => unfold mon; fun_prop
  | add _ _ ih ik => exact ih.add ik
  | scale _ _ ih => exact continuous_const.mul ih

theorem Degree.vertical (hf : Degree n f) :
    ∃ q, Degree n q ∧ ∀ p : Plane, HasDerivAt (fun y => f (p.1,y)) (q p) p.2 := by
  induction hf with
  | basis i j h =>
    refine ⟨_,(Degree.basis i (j-1) (show i+(j-1) ≤ n by omega)).scale j,?_⟩
    intro p
    convert ((hasDerivAt_id' p.2).pow j).const_mul (p.1^i) using 1
    simp only [mon,mul_one]
    ring
  | add _ _ ih ik =>
    obtain ⟨_,ha,ha'⟩ := ih
    obtain ⟨_,hb,hb'⟩ := ik
    exact ⟨_,ha.add hb,fun p => (ha' p).add (hb' p)⟩
  | scale c _ ih =>
    obtain ⟨_,ha,ha'⟩ := ih
    exact ⟨_,ha.scale c,fun p => (ha' p).const_mul c⟩

theorem reduce_eval {ι : Type} (z : ι → Plane) (V : Submodule ℝ (ι → ℝ))
    (hV : ∀ i j, i ≤ d → j ≤ d → (fun a => mon i j (z a)) ∈ V)
    (hu : Degree d f) (hv : Degree d g)
    (hx : ∀ a, (z a).1^(d+1) = f (z a)) (hy : ∀ a, (z a).2^(d+1) = g (z a)) :
    ∀ k : ℕ, ∀ P, Degree k P → (fun a => P (z a)) ∈ V := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro P hp
    induction hp with
    | add _ _ ha hb => exact V.add_mem ha hb
    | scale c _ ha => exact V.smul_mem c ha
    | basis i j hij =>
      by_cases hi : d+1 ≤ i
      · let Q := fun p => f p * mon (i-(d+1)) j p
        have hh : Degree (d+(i-(d+1)+j)) Q := hu.mul (.basis _ _ le_rfl)
        have he : (fun a => mon i j (z a)) = fun a => Q (z a) := by
          funext a
          simp only [Q,mon,← hx,← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
        rw [he]
        exact ih _ (by omega : d + (i-(d+1)+j) < k) Q hh
      by_cases hj : d+1 ≤ j
      · let Q := fun p => mon i (j-(d+1)) p * g p
        have hh : Degree (i+(j-(d+1))+d) Q := (Degree.basis i (j-(d+1)) le_rfl).mul hv
        have he : (fun a => mon i j (z a)) = fun a => Q (z a) := by
          funext a
          simp only [Q,mon,← hy,mul_assoc,← pow_add,Nat.sub_add_cancel hj]
        rw [he]
        exact ih _ (by omega : i+(j-(d+1))+d < k) Q hh
      exact hV _ _ (by omega) (by omega)

theorem separates (a b : Plane) (hab : a ≠ b) :
    ∃ P, Degree 1 P ∧ P a = 1 ∧ P b = 0 := by
  by_cases he : a.1 = b.1
  · have hn : a.2 ≠ b.2 := fun h => hab (Prod.ext he h)
    refine ⟨_,(Degree.snd.sub (Degree.const b.2)).scale (a.2-b.2)⁻¹,?_,?_⟩
    · exact inv_mul_cancel₀ (sub_ne_zero.mpr hn)
    simp
  refine ⟨_,(Degree.fst.sub (Degree.const b.1)).scale (a.1-b.1)⁻¹,?_,?_⟩
  · exact inv_mul_cancel₀ (sub_ne_zero.mpr he)
  simp

theorem reduce_card {ι : Type} [Fintype ι] (z : ι → Plane) (hz : Function.Injective z)
    (hu : Degree d f) (hv : Degree d g)
    (hx : ∀ a, (z a).1^(d+1) = f (z a)) (hy : ∀ a, (z a).2^(d+1) = g (z a)) :
    Fintype.card ι ≤ (d+1)^2 := by
  classical
  let b := fun i : Fin (d+1) × Fin (d+1) => fun a => mon i.1.val i.2.val (z a)
  let V := Submodule.span ℝ (range b)
  have hV (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) : (fun a => mon i j (z a)) ∈ V :=
    Submodule.subset_span (mem_range.mpr ⟨(⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩)
  have hδ (a : ι) : (fun t => if t = a then (1:ℝ) else 0) ∈ V := by
    let S := Finset.univ.erase a
    have hp (i : ι) : ∃ P, Degree 1 P ∧ P (z a) = 1 ∧ (i ≠ a → P (z i) = 0) := by
      by_cases h : i = a
      · exact ⟨_,Degree.const 1,rfl,fun q => (q h).elim⟩
      obtain ⟨P,hP,ha,hi⟩ := separates (z a) (z i) (hz.ne (Ne.symm h))
      exact ⟨P,hP,ha,fun _ => hi⟩
    choose P hP ha hi using hp
    have ht := reduce_eval z V hV hu hv hx hy _ _
      (Degree.prod S (fun i _ => hP i))
    convert ht using 1
    funext t
    split
    · subst t; exact (Finset.prod_eq_one (fun i _ => ha i)).symm
    next h => exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ t⟩)
      (hi t h)).symm
  have ht : V = ⊤ := by
    apply top_unique
    intro w _
    have hm := V.sum_mem (t := Finset.univ) (fun i _ => V.smul_mem (w i) (hδ i))
    convert hm using 1
    ext a
    simp [Finset.sum_apply]
  have h := finrank_range_le_card (R := ℝ) b
  change Module.finrank ℝ V ≤ _ at h
  rw [ht,finrank_top,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] at h
  simpa [pow_two] using h

theorem enclose (S : Set Plane) (hu : Degree d f) (hv : Degree d g)
    (hx : ∀ a ∈ S, a.1^(d+1) = f a) (hy : ∀ a ∈ S, a.2^(d+1) = g a) :
    ∃ T : Finset Plane, T.card ≤ (d+1)^2 ∧ S ⊆ T := by
  classical
  have hi (T : Finset Plane) (h : (T : Set Plane) ⊆ S) : T.card ≤ (d+1)^2 := by
    have ht := reduce_card (fun a : T => a.val) Subtype.val_injective hu hv
      (fun a => hx a (h a.property)) (fun a => hy a (h a.property))
    rwa [Fintype.card_coe] at ht
  have hf : S.Finite := by
    by_contra hc
    obtain ⟨T,hT,ht⟩ := Set.Infinite.exists_subset_card_eq hc ((d+1)^2+1)
    have := hi T hT
    omega
  exact ⟨hf.toFinset,hi _ (by simp),by simp⟩

/-- A small pure-power perturbation gives uniform control of a contour
and its intersections with all the lines of a rectangular mesh. -/
def perturbed (f : Plane → ℝ) (a : ℝ) (n : ℕ) (p : Plane) :=
  f p + a * (p.1^(n+2) + p.2^(n+2))

theorem curve_cert (hf : Degree n f) {a : ℝ} (ha : 0 < a) :
    let G := perturbed f a n
    Continuous G ∧
    (∀ c : ℝ, ∃ T : Finset Plane, T.card ≤ (n+2)^2 ∧
      ∀ p, G p = 0 → p.1 = c → p ∈ T) ∧
    (∀ c : ℝ, ∃ T : Finset Plane, T.card ≤ (n+2)^2 ∧
      ∀ p, G p = 0 → p.2 = c → p ∈ T) ∧
    (∃ T : Finset Plane, T.card ≤ (n+2)^2 ∧
      ∀ p, G p = 0 → p ∉ T → ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun y => G (p.1,y)) b p.2) := by
  intro G
  let u := fun p => -a⁻¹ * f p
  have hu := (hf.up (Nat.le_succ n)).scale (-a⁻¹)
  have he (p : Plane) (hp : G p = 0) : p.1^(n+2) + p.2^(n+2) = u p := by
    unfold G perturbed at hp
    unfold u
    field_simp
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold G perturbed
    exact hf.continuous.add (by fun_prop)
  · intro c
    obtain ⟨T,ht,hT⟩ := enclose {p | G p = 0 ∧ p.1 = c}
      (Degree.const (c^(n+2))) (hu.sub (Degree.const (c^(n+2))))
      (fun p hp => by rw [hp.2]) (by
        intro p hp
        have h := he p hp.1
        rw [hp.2] at h
        change p.2^(n+2) = u p - _
        linarith)
    exact ⟨T,ht,fun _ h1 h2 => hT ⟨h1,h2⟩⟩
  · intro c
    obtain ⟨T,ht,hT⟩ := enclose {p | G p = 0 ∧ p.2 = c}
      (hu.sub (Degree.const (c^(n+2)))) (Degree.const (c^(n+2)))
      (by
        intro p hp
        have h := he p hp.1
        rw [hp.2] at h
        change p.1^(n+2) = u p - _
        linarith) (fun p hp => by rw [hp.2])
    exact ⟨T,ht,fun _ h1 h2 => hT ⟨h1,h2⟩⟩
  obtain ⟨q,hq,hq'⟩ := hf.vertical
  let m : ℝ := ↑(n+2 : ℕ)
  let r := fun p : Plane => q p + a * (m * p.2^(n+1))
  have hr (p : Plane) : HasDerivAt (fun y => G (p.1,y)) (r p) p.2 := by
    have hy := ((hasDerivAt_id' p.2).pow (n+2)).const_add (p.1^(n+2))
    simpa [G,perturbed,r,m] using (hq' p).add (hy.const_mul a)
  have hm : 0 < m := by unfold m; positivity
  let v := fun p : Plane => -(a*m)⁻¹ * (q p * p.2)
  have hv := (hq.mul Degree.snd).scale (-(a*m)⁻¹)
  have hh (p : Plane) (hp : r p = 0) : p.2^(n+2) = v p := by
    unfold r at hp
    unfold v
    rw [pow_succ]
    field_simp
    linear_combination p.2 * hp
  obtain ⟨T,ht,hT⟩ := enclose {p | G p = 0 ∧ r p = 0} (hu.sub hv) hv
    (fun p hp => by
      change p.1^(n+2) = u p - v p
      linarith [he p hp.1,hh p hp.2]) (fun p hp => hh p hp.2)
  exact ⟨T,ht,fun p hp hn => ⟨r p,fun e => hn (hT ⟨hp,e⟩),hr p⟩⟩

end Paired.Sard
