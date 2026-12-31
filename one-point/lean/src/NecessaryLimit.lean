import RowPairs
/-! The pins and their distal limit are indispensable. Any approximation to a return must use a sufficiently large block of badge digits. -/
namespace Lens
noncomputable section
open Blue Joint Set Function Classical Topology TopologicalSpace Filter
variable {K : Set RowState} {s v : Dressed} {i j k n m d t : ℕ} {g h : Hue} {a b : Badge}

theorem every_pin (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K)
    (i : ℕ) : rowInit (bare (pin i)) ∈ K := by
  obtain ⟨z,l,p,v,_,a,b⟩ := meet_fixed rowStep_cont c (pin_meets i)
  obtain ⟨y,d,rfl⟩ := u l
  have h := row_distinct (s:=y) (v:=bare (pin i)) (row_lit d.1) ⟨p,v,b.trans a.symm⟩
  have b : y.1 = pin i := row_unique d.1 h
  have w : y.2 = blankBadge := d.2.resolve_right (fun r => pin_colour i
    (congrArg (fun p : RowLabel => p.2.1) (b.symm.trans r)))
  rwa [← (show y = bare (pin i) from Prod.ext b w)]

theorem every_limit (u : K ⊆ rowSet) (c : Chorus.carries rowStep (rowInit (bare seedLabel)) K) :
    rowInit (bare limitLabel) ∈ K :=
  c.1.mem_of_tendsto (((rowInit_cont.comp bare_cont).tendsto _).comp pins_converge)
    (eventually_of_forall (every_pin u c))

theorem two_dots (v : s ∈ dressedRow) (a : s.1.2.1 i ≠ 0) (b : s.1.2.1 j ≠ 0) : i = j := by
  rcases s with ⟨p,o⟩
  change p.2.1 i ≠ 0 at a
  change p.2.1 j ≠ 0 at b
  have h : p ∈ panelRow := v.1
  rcases h with ⟨g,rfl⟩|⟨r,rfl⟩
  · exact (a rfl).elim
  · have x : i = r := by by_contra u;simp [pin,dot,u] at a
    have y : j = r := by by_contra u;simp [pin,dot,u] at b
    exact x.trans y.symm

theorem two_misses (u : s ∈ dressedRow) (u' : v ∈ dressedRow)
    (b : s.2 ≠ blankBadge) (p : i < m) (q : j < m) (l : i ≠ j)
    (e : take m s.1.2.1 = take m (g + dot i))
    (f : take m v.1.2.1 = take m (g + dot j)) : False := by
  have a : s.1.2.1 = 0 := congrArg (fun z : RowLabel => z.2.1) (u.2.resolve_left b)
  rw [a,map_zero] at e
  have d : take m v.1.2.1 = take m (dot j - dot i) := by
    rw [f,← show g + dot j - (g + dot i) = dot j - dot i by abel,
      map_sub,← e,sub_zero]
  have h := (sees _).mp d i p
  have w := (sees _).mp d j q
  exact l (two_dots u' (by rw [h];simp [dot,l]) (by rw [w];simp [dot,l.symm]))

theorem high_resolution (z : 0 < d) (l : 2 ≤ m)
    (e : ∀ i, ∃ s ∈ dressedRow,
      take m s.1.2.1 = take m (g + dot i) ∧
      take m s.2.val = take m (badge d (g + dot i)).val) :
    m < reach d := by
  by_contra! a
  obtain ⟨i,w,_,v⟩ := all_badges g litBadge z
  obtain ⟨s,u,b,c⟩ := e i
  have x : s.2 ≠ blankBadge := by
    intro h
    have r := ((sees _).mp c 0 (by omega)).trans ((sees _).mp v 0 z)
    simp [h,blankBadge,litBadge,dot] at r
  let other : ℕ := if i = 0 then 1 else 0
  have p : other < m ∧ i ≠ other := by dsimp [other];split <;> omega
  obtain ⟨y,r,k,_⟩ := e other
  exact two_misses u r x (w.trans_le a) p.1 p.2 b k
end
end Lens

#print axioms Lens.every_pin
#print axioms Lens.every_limit
#print axioms Lens.two_dots
#print axioms Lens.two_misses
#print axioms Lens.high_resolution
