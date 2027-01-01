# Eighteen tosses · Lean 4

[Question](src/Reader.lean) · [Statement checks](Claim.lean) · [Answer](src/Answer.lean) · [Scope](../verification.md) · [Recorded output](verification.txt)

## Replay

Use Python 3.10 or later, Lean 4.8.0 (commit `df668f00e6c0`) and a built [Mathlib v4.8.0](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with the dependencies pinned in [its manifest](https://github.com/leanprover-community/mathlib4/blob/b5eba595428809e96f3ed113bc7ba776c5f801ac/lake-manifest.json). Run from the Mathlib checkout.

```sh
lake env python3 -I /absolute/path/to/papers/eighteen/lean/replay.py
```

Alternatively put that compiler on `PATH`, set `LEAN_PATH` to the compiled library directories and run `python3 -I replay.py` here. The compiler must work from a new temporary directory. If using elan, select the version in [lean-toolchain](lean-toolchain) for the process and its children. Use `PROOF_JOBS=1` for a sequential build. The default is two concurrent compilations.

Allow several minutes and several GB of memory. The replay uses no network, no earlier proof files and no Python packages outside the standard library. A successful run ends with `All checks passed.`

## What runs

1. [The original lower check](original/causal18.py) computes 64 iterations. [The original upper check](original/uppercausal18.py) tests all 781 upward closed sets of the forty clocks. These are external integer checks.
2. [witness.py](witness.py) verifies the two input hashes. It computes the lower potential by considering the four responses to the two possible inputs. At eighteen it solves fourteen integer flow problems with augmenting paths and verifies the resulting edges. It also checks the printed example and the worked inequality. To run just these checks, use `python3 -I witness.py`.
3. [prepare.py](prepare.py) uses these integers to generate Lean declarations in a temporary tree. The [lower](src/LowerCheck.lean) and [upper](src/UpperCheck.lean) tests are exact natural-number calculations. Lean checks the witnesses by reduction. The large arrays are stored as base-$2^{24}$ digits. No external verdict is imported as a hypothesis. The original computation and this generation procedure are not themselves formalised.
4. [replay.py](replay.py) builds the 45 modules, including the generated ones and [Claim.lean](Claim.lean). It rejects warnings and proof placeholders. All 269 named theorems are audited against `propext`, `Classical.choice` and `Quot.sound`.
5. [Replay.lean](Replay.lean) reloads the external imports and passes the project's declarations through Lean's kernel replay. It checks 406 theorem constants, including generated constants. It skips 11,582 unsafe or partial auxiliary constants. No theorem may be skipped. This uses the same Lean kernel.
6. The four declarations in [Claim.lean](Claim.lean) must pass. On disposable copies, eight single changes must each give a type mismatch in their own example. These move the threshold, reverse the two boundary cases, enlarge the past, switch the fresh side, equalise the biases, allow a run past the endpoint or change the last compared toss.

## Reading the certificates

The proof establishes the threshold for the actual decoded tables. In particular, a mistaken search heuristic could fail to produce a passing table, but no claim about optimality of that search enters the proof.

- **Seventeen.** [LowerPolicy](src/LowerPolicy.lean) uses any finite predictor updated only from output bits. Its two payments have weighted mean 3,000,000. Subtracting this constant gives the fair bet on page 3. [Deadlines](src/Deadlines.lean) checks which clock states must remain possible. [CostStep](src/CostStep.lean) obtains the fall of 16 in expectation.
- **Eighteen.** The older tables contain integer vectors $A_h,B_h$ of total mass one million each. Put $R_h=2A_h+B_h$. For pairs $(x,z)=(0,0),(0,1),(1,0)$ send supplies $6A_h,R_h,3B_h$ respectively. For each output $x$ meet the demands $w_x R_{h_x}$ along permitted moves. [Balances](src/Balances.lean) proves the resulting probability identities. [PathsCoin](src/PathsCoin.lean) checks every positive eighteen-step path.
- **Two directions.** [Recolour](src/Recolour.lean) returns to the original coin faces. [ExactWait](src/ExactWait.lean) finishes the finite-word proof. [Whole](src/Whole.lean) and [Answer](src/Answer.lean) give the measure-theoretic result. In [Reader](src/Reader.lean) the first coordinate is the output and the second the input. Setting the direction to true gives the output probability of heads three quarters.

The [paper](../paper.md) and [verification guide](../verification.md) distinguish the formal conclusion from its interpretation.
