import MountainPasses.Ridge.Names

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff ENNReal
namespace MountainPasses.Ridge

variable {L V : Type}

namespace Tree

variable {T l r : Tree L V} {a c : L} {v w : V} {p q : V → ℝ}

variable {h : ℝ → ℝ} {s : L ⊕ V → ℂ} {u : L → ℝ → ℝ} {f : ℂ → ℝ}

variable [Fintype L]

/-- Specification using the original leaf and internal vertex names.
The area law holds for the whole component and for every Borel height test. -/
structure Solution (T : Tree L V) (h : ℝ → ℝ) (p : V → ℝ) (s : L ⊕ V → ℂ)
    (u : L → ℝ → ℝ) (f : ℂ → ℝ) : Prop where
  values : MapsTo f disc (Icc 0 1)
  c1 : ContDiff ℝ 1 f
  regular : Regular h f
  smooth : ∀ z, (∀ j, z ≠ s (.inr j)) → ContDiffAt ℝ ∞ f z
  collar : ∃ r : ℝ, r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → f z = 1-‖z‖^2
  critical : ∀ z, fderiv ℝ f z = 0 ↔ ∃ v, z = s v
  summit : ∀ i, SummitAt f (s (.inl i))
  maxima : ∀ z, IsLocalMax f z ↔ ∃ i, z = s (.inl i)
  saddle : ∀ j, f (s (.inr j)) = p j ∧ SaddleAt f (s (.inr j)) (p j)
  paths : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ MountainPasses.high f t,
    IsPathConnected (connectedComponentIn (MountainPasses.high f t) z) ∧
    ∃ i, s (.inl i) ∈ connectedComponentIn (MountainPasses.high f t) z
  joined : ∀ t ∈ Icc (0:ℝ) 1, ∀ a c,
    s (.inl c) ∈ connectedComponentIn (MountainPasses.high f t) (s (.inl a)) ↔
      a = c ∨ ∃ v, T.LCA a c v ∧ t ≤ p v
  ancestor : ∀ a c, a ≠ c → ∃! v, T.LCA a c v
  walk : ∀ a c v, T.LCA a c v →
    s (.inr v) ∈ connectedComponentIn (MountainPasses.high f (p v)) (s (.inl a)) ∧
    s (.inr v) ∈ connectedComponentIn (MountainPasses.high f (p v)) (s (.inl c)) ∧
    passHeight f (s (.inl a)) (s (.inl c)) = p v ∧
    IsGreatest (minima f (s (.inl a)) (s (.inl c))) (p v) ∧
    InteriorPass f (s (.inl a)) (s (.inl c)) (p v)
  distribution : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ MountainPasses.high f t,
    let C := connectedComponentIn (MountainPasses.high f t) z
    (area.restrict C).map f =
      (volume.restrict (Icc t 1)).withDensity (fun y => ENNReal.ofReal (weights s u C y))
  uniform : law f = volume.restrict (Icc (0:ℝ) 1)

theorem Named.solution (hn : T.Named) (H : Ordered hn h p s u f) (hp : T.Rising p)
    (hi : Function.Injective p) (hb : ∀ v, p v ∈ Ioo (0:ℝ) 1) : T.Solution h p s u f where
  values := Realises.values H
  c1 := Realises.c1 H
  regular := Realises.regular H
  smooth z hz := Realises.smooth H z fun j => hz (hn.node j)
  collar := Realises.collar H
  critical z := by
    rw [Realises.critical H]
    exact (hn.label.surjective.exists (p := fun v => z = s v)).symm
  summit i := by
    simpa only [Function.comp_apply,hn.label_tip] using Realises.summit H (hn.tip.symm i)
  maxima z := by
    rw [Realises.maxima H]
    exact (hn.tip.surjective.exists (p := fun i => z = s (.inl i))).symm
  saddle j := by
    simpa only [Function.comp_apply,hn.label_node,Equiv.apply_symm_apply] using
      Realises.saddle H (hn.node.symm j)
  paths t ht z hz := by
    obtain ⟨hp,i,hi⟩ := Realises.paths H t ht z hz
    exact ⟨hp,hn.tip i,hi⟩
  joined _ ht := hn.reads H hp ht
  ancestor a c hac := by
    obtain ⟨v,hv⟩ := exists_lca (hn.tips_all a) (hn.tips_all c) hac
    exact ⟨v,hv,fun _ hw => hn.unique hp hi hw hv⟩
  walk a c v hv := by
    have h0 := Ioo_subset_Icc_self (hb v)
    have hm := hn.meets H hp hi h0 hv
    have hj := (hn.reads H hp h0 a c).mpr (Or.inr ⟨v,hv,le_rfl⟩)
    have he := hn.trip H hp hv
    exact ⟨hm,by rwa [← connectedComponentIn_eq hj],he.2.height.symm,he⟩
  distribution t ht z hz := by
    apply (Realises.distribution H t ht z hz).trans
    unfold branchLaw
    simp_rw [hn.sum_weights]
  uniform := Realises.uniform H

variable [Fintype V]

omit [Fintype L] in
theorem Named.varies (hn : T.Named) {G : (Fin T.nodes.length → ℝ) → ℂ → ℝ}
    (hg : Varies h (chamber (p ∘ hn.node)) G) :
    Varies h (orders p) (fun q => G (q ∘ hn.node)) := by
  have hc : Continuous (fun q : V → ℝ => q ∘ hn.node) :=
    continuous_pi fun _ => continuous_apply _
  have ht (q : V → ℝ) : Tendsto (fun q => q ∘ hn.node) (𝓝[orders p] q)
      (𝓝[chamber (p ∘ hn.node)] (q ∘ hn.node)) :=
    hc.continuousWithinAt.tendsto_nhdsWithin fun _ => hn.member
  constructor
  · exact fun q hq ε hε => (ht q).eventually (hg.continuous _ (hn.member hq) ε hε)
  intro q hq
  obtain ⟨K,hK,hh⟩ := hg.modulus _ (hn.member hq)
  exact ⟨K,hK,(ht q).eventually hh⟩

/-- Theorem 2 for a full binary tree with arbitrary names, fixed distinct
interior sites and smooth positive leaf shares. A single choice works
continuously on the entire region of merger heights in the given order. -/
theorem prescribe (hw : Modulus h) (hf : osgood h ≠ ⊤)
    (hn : T.Named) (hp : T.Rising p)
    (hi : Function.Injective p) (hb : ∀ v, p v ∈ Ioo (0:ℝ) 1)
    (hs : Function.Injective s) (hd : ∀ v, s v ∈ inside)
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) (Icc 0 1))
    (hpos : ∀ i, ∀ y ∈ Icc (0:ℝ) 1, 0 < u i y)
    (hsum : ∀ y ∈ Icc (0:ℝ) 1, ∑ i, u i y = 1) :
    ∃ F : (V → ℝ) → ℂ → ℝ, Varies h (orders p) F ∧
      ∀ q ∈ orders p, T.Solution h q s u (F q) := by
  have hs' : Sites (s ∘ hn.label) := ⟨hs.comp hn.label.injective,fun _ => hd _⟩
  have hu' : Shares (u ∘ hn.tip) :=
    ⟨fun _ => hu _,fun _ => hpos _,fun y hy =>
      (hn.tip.sum_comp (fun i => u i y)).trans (hsum _ hy)⟩
  obtain ⟨G,hg,hG⟩ := in_order hw hf hs' hu' (p := p ∘ hn.node)
    (fun _ => hb _) (hi.comp hn.node.injective)
  exact ⟨_,hn.varies hg,fun q hq => hn.solution (hG _ (hn.member hq))
    (hp.change hq.2) (distinct hi hq) hq.1⟩

end Tree
end MountainPasses.Ridge
