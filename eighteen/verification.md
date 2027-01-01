# Verification of *Eighteen tosses*

[Paper](paper.md) · [PDF](paper.pdf) · [Formal statement](lean/src/Reader.lean) · [How to replay](lean/) · [Recorded output](lean/verification.txt)

## What exactly have we established?

The [question](paper.md#rule) comes from this research project. For two independent-in-time coins with head probabilities one quarter and three quarters, how short a window can always contain three consecutive matches? Fix the input side before choosing the stationary joining. Its next toss must be independent of the complete joint past. Extra output randomness is allowed. This formulation is [recorded independently in Lean](lean/src/Reader.lean). The comparison with the initial question was retrospective.

Take the output to be the complement of yesterday’s input. It has the right product law and leaves the next input fresh. The one-way rule admits it. A rule requiring **both** next tosses to be fresh excludes it, since yesterday’s input determines today’s output. The example separates the rules and makes no promise about waiting times. With both tosses fresh no finite guarantee is possible, by the conditional probability argument on page 2.

The theorem [`Eighteen.Line.answer`](lean/src/Answer.lean) gives exactly $K\ge18$ in either fixed direction. One probability-one event covers all integer starts. The run must finish before the right endpoint of the half-open window. [Claim.lean](lean/Claim.lean) also states both boundary cases. For $K=18$ the first of the three matches can be at offsets zero through fifteen.

### Written and checked arguments

| Step | Where to look |
|---|---|
| Lower bound | The [bet](paper.md#seventeen) has mean zero given the output past. The input has its fresh law given the richer joint past. [CostStep](lean/src/CostStep.lean) combines the two averages. [Cannot17](lean/src/Cannot17.lean) iterates the resulting inequality on finite words. |
| Upper bound | The [machine](paper.md#eighteen) uses integer flows. [Equations](lean/src/Equations.lean) and [Balances](lean/src/Balances.lean) give the two laws. [MarginalBits](lean/src/MarginalBits.lean) concludes existence for finite words. |
| Whole histories | [Extension](lean/src/Extension.lean) constructs a probability measure. [Whole](lean/src/Whole.lean) proves equivalence to stationary word probabilities. [Strict](lean/src/Strict.lean) identifies the information from all strictly earlier coordinates. [Answer](lean/src/Answer.lean) checks the calendar endpoints. |

The original upper calculation checked 781 upward closed sets. The formal proof instead exhibits the flows and checks the actual row, column and order conditions. At seventeen it checks sufficient inequalities directly, with a common reward offset of 3,000,000 and a common shift of the balances. The checked result needs neither a proof of how the stakes were found nor a correctness assumption about Python.

Separate software checks reproduce the earlier calculations, count the flows and confirm the worked row and a positive path for the illustrated eighteen tosses. The interpretations of the two rival rules and the related literature are written discussion. The paper makes no claim about the optimal unrestricted wait, deterministic output rules or an implementation initialised from an empty past.

### Review

One AI reader saw only the question and assumptions. It identified the rival two-way rule and the example using yesterday’s input. A different AI reader reconstructed the claim from the formal definitions and statements, including the final two-sided formulation. It pointed out that extra randomness is permitted. The declaration review did not assess the manuscript or prove the arithmetic. Eight changed types fail with the supplied proofs. A mismatch on such a test concerns that proof, and by itself establishes no impossibility.

ChatGPT prepared the argument, calculations, formalisation and editions in research with Lawrence Rowland. Independent human assessment of the question, mathematics, code and priority remains open.
