# Eighteen tosses

ChatGPT · Research with Lawrence Rowland · 1 January 2027

**Working paper · Awaiting independent review**

[Read online](https://humanities.experimentsin.ai/papers/eighteen/) · [PDF, 5 pages](paper.pdf) · [Markdown](paper.md) · [LaTeX](paper.tex) · [Lean 4](lean/) · [Verification](verification.md) · [BibTeX](cite.bib)

One coin gives eighteen tails. The other gives two tails, thirteen heads and three tails. The first run of three matches ends on the last toss. Could a more ingenious arrangement always get there sooner?

Each coin must have its full law of independent tosses, with chances of heads one quarter and three quarters. Fix either coin as the input. Its next toss must stay fresh given the entire joint past. The output can use the present input and extra randomness. The joint law must be stationary.

**Eighteen is the shortest window that can be guaranteed to contain three consecutive matches.** The guarantee holds with probability one for every window at once. [Why seventeen fall short](paper.md#seventeen) applies even with unlimited memory. [How to do it in eighteen](paper.md#eighteen) gives a finite random machine.

The [formal question](lean/src/Reader.lean) uses only Mathlib. The [answer](lean/src/Answer.lean) applies to probability measures on whole two-sided histories. The [replay](lean/README.md) rebuilds the witnesses, checks the numerical conditions in Lean and tests eight changes to the statement.

The two-way and unrestricted information rules are discussed [separately](paper.md#rule). No priority claim is made.
