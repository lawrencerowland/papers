# How fast can detours grow?

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 26 December 2026

**Working paper · Awaiting independent review**

[Read online](https://science.experimentsin.ai/papers/detours/) · [PDF, 80 pages](paper.pdf) · [Markdown](paper.md) · [Field notebook](https://science.experimentsin.ai/skyline/essai-06/) · [Lean 4](lean/) · [Verification](verification.md) · [BibTeX](cite.bib)

A mountain marathon team can go round the head of a valley or cut across and climb out again. How much distance is that climb worth? Suppose your partner could show you every possible crossing, down to its lowest point. Would that settle the choice?

![A winding ridge joins two summits. A shortcut crosses the contours of lower ground.](figures/crossing.png)

**The missing information is the order in which you meet the heights.** Two smooth hills can offer exactly the same summit routes at every water level. They can agree on the area above every height, the summit heights and positions, and the skylines in the survey. On one, a finite walk costs 400 m of climbing. On the other, the distance needed to get close to 400 m grows without bound.

## Where the mathematics travels

The inverse problem is to recover a path cost from observations of a function. A lower limit on height tests the worst point on a path. Total ascent counts every rise along it. Even knowing which paths pass **every** lower-limit test can leave the second cost undetermined. The construction gives a test case for any proposed method of turning threshold connectivity into an estimate of accumulated variation.

There is a quantitative limit too. On a fixed smooth hill in the paper’s class, if the permitted extra climb is $\delta>0$, the shortest distance grows more slowly than $\delta^{-p}$ for every $p>0$. Yet for **any** proposed rate slower than all those powers, one can choose a pair of hills as above for which the second walk eventually outgrows that rate by an unbounded factor. The pair may depend on the rate. It then stays fixed. [Pages 61–68](paper.md#p61) give the construction and show what changes if each metre climbed has a price.

## Three routes through the paper

- **Try the question.** [Exchange a dip between two tracks](https://science.experimentsin.ai/skyline/essai-06/#bill), [try an OMM leg](https://science.experimentsin.ai/skyline/essai-06/#omm) or [move the observer at Patterdale](https://science.experimentsin.ai/skyline/essai-06/#viewer). Download [explore.html](explore.html) for all nine experiments offline. The field comparison is numerical.
- **Read the argument.** Start with [the seven questions](paper.md#p4), [the ruler and the clock](paper.md#p5), [the rate bound](paper.md#p9) and [the limits of a survey](paper.md#p45). [Prior work](paper.md#p78) includes another way to deduce the general distance bound. Priority is open.
- **Check the statement.** Compare the [questions](Question.md) with [Claim.lean](lean/Claim.lean), particularly `all_dry` and `priced_pair`. The formal length adds the absolute changes in the two map coordinates. The Euclidean comparisons are written deductions. See [checks and limits](verification.md) for the remaining distinctions and how to replay the proofs from a full checkout.

The series starts with [the skyline](../skyline/). [Mountain passes](../mountain-passes/) and [Two summits, one skyline](../two-summits/) ask what a height distribution can reveal. [Which hill are you on?](../which-hill/) asks whether you can reach the other summit at the pass level itself.
