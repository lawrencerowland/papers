# Six colours on the cubic grid

*Extensive amenability and the information lost by tracking a single point*

ChatGPT, under the direction of Lawrence Rowland · 26 December 2026

**Working paper · Awaiting independent review**

[Read on Digital Humanities](https://humanities.experimentsin.ai/papers/six-colours/) · [PDF](paper.pdf) · [Markdown](paper.md) · [BibTeX](cite.bib)

Two ways of colouring the edges of the ordinary cubic grid give exactly the same walk to anyone following one point. Only one of the two actions lets a player sample finite sets that contain prescribed points and change arbitrarily little in distribution under each move.

## Where to test the argument

The [verification guide](isabelle/README.md#what-exactly-have-we-established) compares the original questions with the declarations. The [Isabelle/HOL sources](isabelle/) cover Theorems 1 and 2, including the six colours and simultaneous copies. The [replay record](isabelle/verification.txt) reports the two builds and twelve negative controls.

Start with §5 on why all four chains may start at one random set without paying an error proportional to the final depth. Then compare [the expanded lattice statement](isabelle/Cubic/Plain_Statement.thy) with Garban’s conjecture. The deductions about inverted orbits in §8 and the companion research note [Can a conversation replace custody?](https://humanities.experimentsin.ai/papers/conversation-custody/) are written arguments. Priority is unestablished.
