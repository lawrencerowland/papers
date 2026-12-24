# Did we answer the original question?

Check the main claim of each paper selected for the hub. A proof checker can establish what follows from definitions. Whether they capture the question is a separate judgement.

## Before solving

Save the question, intended result, definitions, assumptions and source passages. Keep the first version and explain later changes. For work already under way, use the earliest available record and mark the comparison retrospective.

Give a fresh reader only the question and sources. Ask for a plausible rival reading and a case where the answers differ. Record both predictions before showing the solution. Test the definitions on that case and check that the assumptions can actually hold.

## Before release

Ask a second reader to reconstruct the claim from the formal statements and definitions alone, or from the calculation and inputs. Compare with the original question and manuscript. Check what is counted, what stays fixed and which choices may depend on others.

Fix a mismatch or state the narrower result beside the opening question. Explain any new assumption, missing step or different proof. Say where AI was used and what still needs independent review. Ask the author about meaning in ordinary language. For instance, “If A is absent and B matches A’s profile, should that count?” Whoever prepares the proof runs and reports the technical checks.

Use formal proofs selectively. For Lean, keep a short, separately reviewed `Claim.lean` stating the expected types independently of the proofs. Run it with the existing replay and axiom audit. Test a deliberately wrong reading on a disposable copy. Use equivalent checks where available in other systems. Revisit the comparison and rerun affected checks when definitions, evidence or dependencies change.

## What exactly have we established?

Use this heading in the existing verification guide. Keep it short.

- What was asked? Link the source and identify the decisive assumption.
- Which example separates the readings? Give both answers.
- Which theorem, calculation or written argument establishes which part?
- What changed, and what still needs independent checking?

### Examples

[One profile, two people](whose-necessity/verification.md#what-exactly-have-we-established) · [Eight gauge sections, one bulletin](river-highs/verification.md#what-exactly-have-we-established) · [A conditional proof in Isabelle](two-steps/isabelle/README.md#what-exactly-have-we-established)

The comparisons added on 24 December 2026 were retrospective. One AI reader saw the questions alone. A second read selected declarations and definitions from the six Lean projects without the manuscripts. Lean rejected a deliberately altered statement for each paper in a one-off test. Independent human review remains open.

Adapted from the [draft Golden Library standard](https://github.com/formal-math-library/quantum-topology/blob/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/STANDARD.md) and its [Lean statement check](https://github.com/formal-math-library/quantum-topology/blob/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/library/Check/R0001.lean).
