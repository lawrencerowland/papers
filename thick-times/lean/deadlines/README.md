# When can we set one deadline for every calendar?

Mathematical supplement to *A dynamically thick set with no countable representation*, 27 December 2026. This concerns the proposed modification after Lemma 7.4 on [p. 161 of Glasscock and Le](https://doi.org/10.1017/etds.2026.10331). We retain the robustness requirement of Theorem D and Question 7.3. Without it, the single calendar A together with the full set of days always suffices.

## The result

Use the indexing of the companion proof. Coordinate i means day i+1. Write [t,t+n) for the n coordinates beginning at t. Identify a calendar B with its binary indicator. A set is thick if it contains intervals of every finite length and syndetic if it has bounded gaps. The test sets S are the dynamically syndetic sets. Each contains all positive visits of one point to one nonempty open set in a minimal compact metric system. In particular S is syndetic. A family of calendars is robust when for each S some member B has S ∩ B syndetic.

For a set A the following conditions are equivalent.

1. A robust family is a countable union of compact families, and for each B in it there exists a thick H with B ∩ H ⊆ A. No regularity in the choice of H is required.
2. There is one compact robust family. Every B in it contains A, and H(B) = A ∪ Bᶜ is thick. This H is continuous on the whole binary cube and B ∩ H(B) = A for each member.
3. We can prescribe one function d on the nonnegative integers. For **every** test set S there are positive h and k such that for **every** n ≥ k there is a start t between n and d(n) inclusive such that each j in [t,t+n) has a hit of A ∩ S in [j,j+h).

This includes the intermediate formulations with exact union and continuity on the chosen family. Increasing k to be positive is harmless. A gap h of zero cannot work for positive n. No uniform bound on h or k across the test sets is asserted.

## Proof

**1 implies 2.** For a calendar B in compact piece m retain all of A, erase everything else before m and keep the rest of B. In symbols take A ∪ (B ∩ [m,∞)). The operation is continuous for each m. Its outputs on the mth piece form a compact family. Adjoin A to the union of these families. This union is compact because all the late pieces agree with A on any prescribed finite beginning. Finite deletion preserves bounded gaps. Each new calendar C satisfies C ∩ H ⊆ A for the original witness H. Therefore A ∪ Cᶜ contains H and is thick. Condition 2 immediately implies 1.

**2 implies 3.** For each n and B choose an interval of length 2n starting at t ≥ n on which B is contained in A. A fixed choice of t is an open condition on B. By compactness there is a common upper bound d(n) on a possible start for every B. For S choose B with S ∩ B syndetic, say with gap h. For n ≥ h the first n positions of the chosen interval supply the starts in condition 3.

**3 implies 2.** Increase d(n) to at least n. Take all B ⊇ A which, for every n, are contained in A throughout some [t,t+n) with n ≤ t ≤ d(n). The family is compact. Each n imposes a finite union of closed conditions. It remains to show robustness. Given S, h and k in condition 3, add to A exactly the positions j ≥ 2k for which [j,j+h) misses A ∩ S. The resulting B meets S with bounded gaps. Starting late enough, wait for an element j of S. Either j was added, or the next h positions contain an element of A ∩ S. For n ≥ k the interval in condition 3 contains no added point. For smaller n use [n,2n). This proves robustness.

## Splitting

Put b(0) = 0 and b(i+1) = d(b(i)) + 2b(i) + 1. Keep A in any infinite selection of the bands [b(i),b(i+1)). The result still satisfies condition 3. For a requested length n choose a selected i ≥ n and use d(b(i)) as the new deadline. Once n exceeds k and h for S, condition 3 at length b(i) supplies all the required hits inside band i. Consequently we can divide A into countably many disjoint dynamically thick sets, each with a compact description. Use any partition of the band indices into infinitely many infinite parts.

This is a conditional splitting theorem. The counterexample to 7.3 has such a compact description. Whether every dynamically thick set admits such deadlines is a separate question. The equivalence by itself settles neither the general splitting question nor its pointwise recurrence variant.

## Rechecking

Keep the [main Lean sources](../) in the parent directory. This supplement contains only the additional proof files, and checks the exact seven base file digests before using them. Use Lean 4.8.0, Mathlib v4.8.0 and Python 3.10 or newer, with the same library paths as the paper. Run in this directory

```sh
python3 -I replay.py ..
```

Alternatively run the latter command through `lake env` in that prepared Mathlib checkout using absolute paths for both the replay driver and the parent directory. The driver makes no downloads.

See `Shorten`, `OneCompact` and `SigmaAndCompact` for the reduction to one compact family. The named equivalence `sigma_iff` is phrased with the paper's compact description. The proof constructs the stronger normalized version explicitly. The modules `Deadlines` and `Windows` give the two directions of `criterion`. In `StrongPartition` see `thinning` and `split`. All six files use namespace `ThickTimes.Regular`.

The clean build checks 103 base theorems and 33 further named theorems, including lemmas, with only propext, Classical.choice and Quot.sound permitted. Kernel replay uses the same Lean kernel, checks all 162 theorem constants including generated ones, and skips 79 unsafe or partial auxiliary constants. The eight changed obligations fail with the supplied proofs. This tests sensitivity. It does not resolve the mathematical interpretation or priority.
