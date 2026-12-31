import Supply

/-!
C is the retained part of the mask with every root bit zero.
The blue calendar is the complement among positive days.
Changing the root bits makes a test word whose positive blue hits
are confined to the corresponding second slots.
-/
namespace Blue
noncomputable section
open Label Classical

def off : Word := fun _ => false

/-- The only return properties used in the obstruction. The usual
visit set of a point to an open neighbourhood includes time zero here. -/
structure Returns (S : ℕ → Prop) : Prop where
  zero : S 0
  gaps : Often S
  multiples : ∀ d, 0 < d → ∃ t, 0 < t ∧ d ∣ t ∧ S t
  three : ∀ d, 0 < d → ∀ m n, S m → S n →
    Often (fun r => 0 < r ∧ d ∣ r ∧ S r ∧ S (r+m) ∧ S (r+n))

namespace Scale

def keep (D : Scale) (Z : PairSeq) (t : ℕ) :=
  D.raw off t = true ∧ ∀ k, D.level k t → Z k true t = true ∧
    ∀ i < k, (D.loc off k t).bits i = false → Z i false t = true

def blue (D : Scale) (Z : PairSeq) : Set ℕ := {t | 0 < t ∧ ¬D.keep Z t}

def permit (D : Scale) (Z : PairSeq) (s : Word) (t : ℕ) (k : ℕ) :=
  s k = true ∧ (∀ i < k, (D.loc s k t).bits i = s i) ∧ ∀ i ≤ k, Z i (s i) t = true

def lit (D : Scale) (Z : PairSeq) (s : Word) (t : ℕ) :=
  D.raw s t = true ∧ ∀ k, D.level k t → D.permit Z s t k

def lamp (D : Scale) (Z : PairSeq) (s : Word) : Word :=
  fun t => decide (D.lit Z s t)

variable (D : Scale) {Z : PairSeq} {s : Word} {r t k i j : ℕ}

theorem on_iff (Z : PairSeq) (s : Word) (t : ℕ) :
    D.lamp Z s t = true ↔ D.lit Z s t := decide_eq_true_iff _

theorem lamp_starts (Z : PairSeq) (s : Word) : D.lamp Z s 0 = true := by
  apply (D.on_iff _ _ _).mpr
  refine ⟨?_,fun k h => (h.2 (Nat.dvd_zero _)).elim⟩
  rw [raw,if_pos (Nat.dvd_zero _),D.early _ (D.positive _)]
  rfl

theorem gap (v : D.Ample Z) (s : Word) (a : ℕ) :
    ∃ t, a ≤ t ∧ t ≤ a + 2*D.p 1 ∧ D.lamp Z s t = true := by
  obtain ⟨r,l,h,o,g⟩ := D.odd_supply v s a
  refine ⟨r,l,h,(D.on_iff _ _ _).mpr ⟨g,fun k p => ?_⟩⟩
  exact (o (Nat.dvd_trans (D.even k) p.1)).elim

theorem confined (a : t ∈ D.blue Z) (p : D.lamp Z s t = true) :
    ∃ k, s k = true ∧ D.region k t := by
  by_contra! e
  have o : ∀ k, D.region k t → s k = off k := by
    intro k h
    cases v : s k
    · rfl
    · exact (e k v h).elim
  obtain ⟨b,u⟩ := (D.on_iff _ _ _).mp p
  apply a.2
  rw [D.raw_out _ _ o] at b
  refine ⟨b,fun k l => ?_⟩
  obtain ⟨m,w,q⟩ := u k l
  refine ⟨by simpa [m] using q k le_rfl,?_⟩
  intro i h y
  have g := D.outside s off o (Nat.le_of_dvd a.1 l.1)
  have d : s i = false := by rw [←w i h,g,y]
  simpa [d] using q i h.le

theorem copied (g : Guards Z) (ks : s k = true)
    (h : D.level k r) (m : Match k (D.loc s k r) (root s))
    (v : Same Z s (k+1) (D.p k) r) (p : t < D.p k) :
    D.lamp Z s (r+t) = D.lamp Z s t := by
  have a : Match k (D.loc s k (r+t)) (D.loc s k t) := by
    rw [D.inside s h.1 p le_rfl,D.early s p]
    exact m
  have w := D.raw_copy h.1 a
  by_cases pos : t = 0
  · subst t
    rw [Nat.add_zero,D.lamp_starts,D.on_iff]
    refine ⟨?_,fun i l => ?_⟩
    · exact w.trans (((D.on_iff _ _ 0).mp (D.lamp_starts Z s)).1)
    · rw [D.unique l h]
      refine ⟨ks,m.2,fun i l' => ?_⟩
      simpa only [Nat.add_zero,g.starts] using v i (Nat.lt_succ_of_le l') 0 (D.positive _)
  have limits : ∀ i, D.level i (r+t) → i < k := by
    intro i f
    by_contra! q
    have z := Nat.dvd_trans (D.divides q) f.1
    exact (not_le_of_gt p) (Nat.le_of_dvd (Nat.pos_of_ne_zero pos)
      ((Nat.dvd_add_right h.1).mp z))
  have eq : ∀ i, D.level i (r+t) ↔ D.level i t := by
    intro i
    by_cases e : i < k
    · exact D.level_shift e h.1
    · exact iff_of_false (fun u => e (limits i u)) (fun u => e (D.under u p))
  have test : ∀ i, D.level i t →
      (D.permit Z s (r+t) i ↔ D.permit Z s t i) := by
    intro i f
    have l := D.under f p
    have d := (D.below h.1 a l.le).2
    have e : ∀ j ≤ i, Z j (s j) (r+t) = Z j (s j) t := fun j q =>
      v j (by omega) t p
    unfold permit
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨x,y⟩
      exact ⟨fun j q => (d j q).symm.trans (x j q),
             fun j q => (e j q).symm.trans (y j q)⟩
    · rintro ⟨x,y⟩
      exact ⟨fun j q => (d j q).trans (x j q),
             fun j q => (e j q).trans (y j q)⟩
  apply Bool.eq_iff_iff.mpr
  rw [D.on_iff,D.on_iff,lit,lit,w]
  exact and_congr Iff.rfl ⟨fun z i f => (test _ f).mp (z _ ((eq _).mpr f)),
      fun z i f => (test _ ((eq _).mp f)).mpr (z _ ((eq _).mp f))⟩

theorem uniform (g : Guards Z) (v : D.Ample Z) (u : ∀ n, ∃ k ≥ n, s k = true) :
    Uniform (D.lamp Z s) := by
  intro n
  obtain ⟨k,l,d⟩ := u n
  have e := D.strict.id_le k
  apply (D.supply v s k).weaken
  rintro r ⟨h,m,a⟩ i p
  exact D.copied g d h m a (by omega)

theorem must_hit (g : Guards Z) {S : ℕ → Prop} (u : Returns S) :
    ∃ m ∈ D.blue Z, S m := by
  by_contra! e
  have incl : ∀ m, 0 < m → S m → D.keep Z m :=
    fun m p f => by_contra fun v => e m ⟨p,v⟩ f
  obtain ⟨h,l⟩ := u.gaps
  obtain ⟨m,b,f,d⟩ := u.multiples _ (D.positive (h+1))
  obtain ⟨k,w,x⟩ := D.which b f
  obtain ⟨n,y,z,a⟩ := l (D.p k)
  have p := D.positive k
  have r : D.region k n := by
    have := D.strict.id_le k
    exact ⟨y,by omega⟩
  have hit := (incl n (by omega) a).1
  apply g.bad k m
  apply (u.three _ (D.positive (k+1)) m n d a).weaken
  rintro t ⟨l',tk,st,sm,sn⟩
  obtain ⟨j,bj,q⟩ := D.which l' tk
  have kj : k < j := bj
  have offbit : (D.loc off j t).bits k = false := by
    rw [← D.aligned_root off q.1 bj]
    cases c : (D.loc off (k+1) t).bits k
    · rfl
    · have h' := (incl (t+n) (by omega) sn).1
      rw [D.clash off tk r rfl c,hit] at h'
      contradiction
  exact ⟨((incl t l' st).2 j q).2 k kj offbit,
    ((incl (t+m) (by omega) sm).2 k ((D.level_shift (Nat.lt_succ_self k) tk).mpr x)).1⟩

end Scale
end
end Blue

#print axioms Blue.Scale.on_iff
#print axioms Blue.Scale.lamp_starts
#print axioms Blue.Scale.gap
#print axioms Blue.Scale.confined
#print axioms Blue.Scale.copied
#print axioms Blue.Scale.uniform
#print axioms Blue.Scale.must_hit
