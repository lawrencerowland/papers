# Reconstructing merge trees from anonymous measurements

**Lawrence Rowland · Experiments in AI · 21 December 2026**  
**Paper 2 · Draft 1 · Not reviewed**

[Typeset PDF](paper.pdf) · [Read on GitHub](paper.md) · [TeX source](paper.tex) · [Verification and proof audit](verification.md) · [Cite](cite.bib)

At each height, suppose we know how large every island is, with no names to carry from one height to the next. Can we recover which peaks joined together?

Two curves can meet without creating any uncertainty about the tree. Pages 1 and 8 show a four-peak example in which either exchange on its own is harmless, but taking both exchanges in order changes the answer. The proof shows that whenever any alternative parent is possible in the atomless model, some change is possible in at most two switches.

## Where to start

| Question | Pages in the paper |
| --- | --- |
| What information does the observer receive? | 2–3 |
| What would an alternative tree have to do? | 4–8 |
| Can finitely many noisy samples settle the question? | 9–10 |
| How often does one random reading fail? What does adding ordinary area buy? | 11–15 |
| What can a saddle tell the observer? | 16–17 |
| How many different trees can give the same readings? | 18–20 |
| Are the examples realisable by smooth functions on a disc? | 21–23 |
| Which infinite lists work? | 24–29 |
| What was already known, and what was tested? | 30–32 |

[Paper 1](../mountain-passes/) asks what a single total can tell us about a mountain pass. Here the readings come separately for each island, with the names removed.

The last theorem gives a sharp contrast. Weight area at height z by exp(a z). For every fixed smooth landscape in the paper, the positive integers include an exponent that works stably. A single pair of smooth landscapes can agree at all powers of two. The distinction is controlled by a reciprocal sum. Section 23 states the precise quantifiers for general increasing sequences, including the distinction between one reading and several unpaired readings.

The target is the unordered binary tree with heights. It has no leaf labels. The paper makes no claim about named routes, the unique reconstruction of a landscape or priority.

## Run the checks

For the exact four-peak experiment run the following command in this directory. It needs only Python's standard library.

```sh
python3 -B checks/crossings.py
```

For every test, use the packages in [requirements.txt](requirements.txt) and run

```sh
python3 -B verify.py
```

The results folder contains the recorded output for comparison. The verification note explains what is exact, what uses numerical tolerances and which conclusions rely on proof. The checks work offline. The supplied PDF is the reference rendering. The script below rebuilds it from source with Tectonic and the prebuilt figures.

```sh
tectonic --untrusted paper.tex
python3 -B checks/math_text.py
python3 -B checks/pdf.py
```

The last check expects the supplied 32-page layout. A different font installation can change the page breaks. To regenerate the five diagrams, run `python3 -B figures/draw.py` before typesetting. The vector originals are included, so this is optional.

Lawrence Rowland initiated and directed the study. GPT-6 developed the arguments, searched the literature, drafted the text and wrote the computations. The mathematical arguments await independent review.
