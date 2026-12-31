import ProximityAndChains
import ListCarrier
/-! For a plan with intrinsic upper returns all individual tolerances can be replaced by one tolerance. A different companion can be used on every date. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
open Metric
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : X → X} {x y z : X} {K J U V : Set X}
variable {P : ℕ → Set X} {ε δ : ℝ} {n b t : ℕ}

def travelsNear (T : X → X) (x : X) (K : Set X) :=
  ∀ ε : ℝ, 0 < ε → Often (fun n => 0 < n ∧ ∃ y ∈ K, dist (T^[n] x) (T^[n] y) < ε)

theorem follows (h : individualRadii T x K) : travelsNear T x K := by
  intro r u
  obtain ⟨_,b⟩ := h (fun _ => r) (fun _ => u)
  apply b.weaken
  rintro t ⟨p,y,_,l⟩
  exact ⟨p,y.val,y.property,l⟩

theorem finite_control (c : Continuous T) (l : 0 < ε) (b : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ≤ b, ∀ y z, dist y z < δ → dist (T^[i] y) (T^[i] z) < ε := by
  induction b with
  | zero =>
    exact ⟨ε,l,fun i a y z u => by rw [Nat.eq_zero_of_le_zero a];exact u⟩
  | succ b ih =>
    obtain ⟨δ,p,h⟩ := ih
    obtain ⟨r,q,d⟩ := uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (c.iterate (b+1))) ε l
    refine ⟨min δ r,lt_min p q,fun i a y z u => ?_⟩
    rcases eq_or_lt_of_le a with rfl|w
    · exact d (u.trans_le (min_le_right _ _))
    · exact h i (Nat.le_of_lt_succ w) _ _ (u.trans_le (min_le_left _ _))

theorem travel_carries (c : Continuous T) (w : IsClosed K) (h : recursAbove T K)
    (a : travelsNear T x K) : Chorus.carries T x K := by
  obtain ⟨_,_,_,y,d,_⟩ := (a 1 one_pos).late 0
  refine ⟨w,⟨y,d⟩,fun V o s => ?_⟩
  obtain ⟨r,p,g⟩ := w.isCompact.exists_cthickening_subset_open o s
  have q := half_pos p
  obtain ⟨b,u⟩ := h _ isOpen_thickening (self_subset_thickening q _)
  obtain ⟨δ,l,v⟩ := finite_control c q b
  obtain ⟨m,f⟩ := a δ l
  refine ⟨m+b,fun i => ?_⟩
  obtain ⟨t,j,k,_,z,e,hz⟩ := f i
  obtain ⟨n,b₁,b₂,b₃,w⟩ := u t
  have g' : thickening r K ⊆ V := (thickening_subset_cthickening _ _).trans g
  refine ⟨n,by omega,by omega,b₃,g' (mem_thickening_iff.mpr ?_),
    fun _ l => g' (thickening_mono (half_lt_self p).le _ (w l))⟩
  obtain ⟨z',d',e'⟩ := mem_thickening_iff.mp (w e)
  have b' := v (n-t) (by omega) _ _ hz
  rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel b₁] at b'
  refine ⟨z',d',(dist_triangle _ (T^[n] z) _).trans_lt ?_⟩
  exact (add_lt_add b' e').trans_eq (add_halves r)

theorem moving_test (c : Continuous T) :
    Chorus.carries T x K ↔ IsClosed K ∧ recursAbove T K ∧ travelsNear T x K :=
  ⟨fun a => ⟨a.1,upper_of_carries a,follows ((assigned_test c).mpr (carries_escorts c a))⟩,
    fun a => travel_carries c a.1 a.2.1 a.2.2⟩
end
end Lens

#print axioms Lens.follows
#print axioms Lens.finite_control
#print axioms Lens.travel_carries
#print axioms Lens.moving_test
