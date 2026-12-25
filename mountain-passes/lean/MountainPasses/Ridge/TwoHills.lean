import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import MountainPasses.Ridge.Prescribe

noncomputable section
open Set Filter Topology MeasureTheory Metric Real
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge.Example

/-- Every sub-Lipschitz power supplies a genuine finite-integral modulus. -/
theorem power {α : ℝ} (ha : α ∈ Ioo (0:ℝ) 1) :
    Modulus (fun x => x^α) ∧ osgood (fun x => x^α) ≠ ⊤ := by
  refine ⟨⟨(continuous_rpow_const ha.1.le).continuousOn,fun _ hx _ _ h =>
    rpow_le_rpow hx.1 h ha.1.le,(concaveOn_rpow ha.1.le ha.2.le).subset
      Icc_subset_Ici_self (convex_Icc _ _),zero_rpow ha.1.ne',one_rpow _⟩,?_⟩
  have hi : IntegrableOn (fun x => x ^ (-α)) (Ioo (0:ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [ha.2])
  have he : osgood (fun x => x^α) =
      ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (x^(-α)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [reciprocal,one_div,rpow_neg hx.1.le]
  rw [he]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => rpow_nonneg hx.1.le _)).mpr hi

theorem square_root : Modulus Real.sqrt ∧ osgood Real.sqrt ≠ ⊤ := by
  rw [funext Real.sqrt_eq_rpow]
  exact power (by norm_num)

def pair : Tree Bool Unit := .fork (.leaf false) () (.leaf true)

theorem named : pair.Named := by
  constructor
  · simp [pair,Tree.tips]
  · intro i;cases i <;> simp [pair,Tree.tips]
  · simp [pair,Tree.nodes]
  intro i;cases i;simp [pair,Tree.nodes]

theorem root : pair.LCA false true () := .across (by simp [Tree.tips]) (by simp [Tree.tips])

def site : Bool ⊕ Unit → ℂ
  | .inl false => -(1/2)
  | .inl true => 1/2
  | .inr _ => 0

theorem different : Function.Injective site := by
  rintro (a|a) (b|b) <;> cases a <;> cases b <;> norm_num [site]

theorem interior (v) : site v ∈ inside := by
  rcases v with a|a <;> cases a <;> norm_num [inside,site,norm_div]

def share (k : ℝ) (i : Bool) (_ : ℝ) := if i then 1-k else k

def Family (k : ℝ) (F : (Unit → ℝ) → ℂ → ℝ) :=
  Varies Real.sqrt (Tree.orders (fun _ : Unit => 1/2)) F ∧
    ∀ s ∈ Ioo (0:ℝ) 1, pair.Solution Real.sqrt (fun _ => s) site (share k) (F (fun _ => s))

theorem family {k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) : ∃ F, Family k F := by
  have hr : pair.Rising (fun _ => 1/2) := by simp [pair,Tree.Rising,Tree.nodes]
  obtain ⟨F,hf,he⟩ := Tree.prescribe square_root.1 square_root.2 named hr
    (fun _ _ _ => Subsingleton.elim _ _) (by intro;norm_num) different interior
    (u := share k) (fun _ => contDiffOn_const)
    (by intro i y _;cases i;exact hk.1; exact sub_pos.mpr hk.2)
    (by intro y _;simp [share])
  exact ⟨F,hf,fun s hs => he _ ⟨fun _ => hs,fun _ _ h => (lt_irrefl _ h).elim⟩⟩

def island (f : ℂ → ℝ) (i : Bool) :=
  connectedComponentIn (MountainPasses.high f (1/2)) (site (.inl i))

variable {k s : ℝ} {f : ℂ → ℝ}

abbrev PairAt (k s : ℝ) (f : ℂ → ℝ) :=
  pair.Solution Real.sqrt (fun _ => s) site (share k) f

theorem walk (h : PairAt k s f) : passHeight f (-(1/2)) (1/2) = s :=
  (h.walk false true () root).2.2.1

theorem joined (h : PairAt k s f) (i j : Bool) :
    site (.inl j) ∈ island f i ↔ i = j ∨ 1/2 ≤ s := by
  rw [island,h.joined _ (by norm_num)]
  constructor
  · rintro (hi|⟨v,_,hv⟩)
    · exact Or.inl hi
    exact Or.inr hv
  rintro (rfl|hs)
  · exact Or.inl rfl
  by_cases he : i = j
  · exact Or.inl he
  obtain ⟨v,hv,_⟩ := h.ancestor i j he
  exact Or.inr ⟨v,hv,hs⟩

theorem site_high (h : PairAt k s f) (i : Bool) :
    site (.inl i) ∈ MountainPasses.high f (1/2) :=
  ⟨inside_subset (interior _),(show (1:ℝ)/2 ≤ 1 by norm_num).trans_eq (h.summit i).1.symm⟩

theorem components (h : PairAt k s f) (z : ℂ) (hz : z ∈ MountainPasses.high f (1/2)) :
    connectedComponentIn (MountainPasses.high f (1/2)) z = island f false ∨
      connectedComponentIn (MountainPasses.high f (1/2)) z = island f true := by
  obtain ⟨i,hi⟩ := (h.paths _ (by norm_num) z hz).2
  cases i
  · exact Or.inl (connectedComponentIn_eq hi)
  exact Or.inr (connectedComponentIn_eq hi)

theorem same_island (h : PairAt k s f) : island f false = island f true ↔ 1/2 ≤ s := by
  constructor
  · intro he
    have ht : site (.inl true) ∈ island f false := he.symm ▸ mem_connectedComponentIn (site_high h true)
    exact ((joined h _ _).mp ht).resolve_left (by decide)
  exact fun hs => connectedComponentIn_eq ((joined h _ _).mpr (Or.inr hs))

end MountainPasses.Ridge.Example
