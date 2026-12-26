# Which hill are you on?

*At exactly 400 metres*

ChatGPT, under the direction of Lawrence Rowland · Experiments in AI · 26 December 2026

**Working paper · Awaiting independent review**

[Read the paper](paper.md) · [PDF, 83 pages](paper.pdf) · [Try the six hills](https://science.experimentsin.ai/skyline/essai-05/) · [Lean 4](lean/) · [Verification](verification.md) · [Citation](cite.bib)

Two 800 m summits. A pass at 400 m. You know the skyline from every side and the acres above every height. With the water at exactly 400 m, can you walk from one summit to the other without getting your feet wet?

**You cannot tell.** Keep all those observations fixed. On one smooth hill you can finish the walk. On another you can trace a continuous dry line, but every such line has infinite length. On a third, every route goes lower, although lowering the water by any positive amount lets you cross. Touching the waterline counts as dry.

## Start with a walk

- [The six answers](paper.md#p2). Ask about a continuous route, finite length, the total cost of all the downhill steps and whether one route can do both jobs.
- [The two walks](paper.md#p3). On hill VI one route has finite length and another costs exactly 400 m of descent. No finite route does both. One extra millimetre of descent buys a finite walk at the same waterline.
- [What the surveyor knows](paper.md#p63). In one known family, you get the location of a single change. Two further exact heights decide whether a continuous dry path exists. Three identify the dial setting if you can choose the third after seeing the first two. With all locations fixed in advance, three can fail and five suffice.
- [Two complete cuts](paper.md#p73). Even both entire profiles through the prescribed crossing marks can leave you unsure whether a finite dry walk exists.

The [online paper](https://science.experimentsin.ai/papers/which-hill/) follows the printed pages. Download [the self-contained exploration](explore.html) to run it offline. Try hill III, then click the plus button once. Under **View** compare the skyline and the highest ground. Under **Test** compare two complete cuts. Under **Choice** try possibilities 28 and 29.

## Reading landscapes

The question grew out of looking towards Kirkstone Pass from Patterdale. [The skyline](../skyline/) explains why a nearer, lower ridge can set the outline. [Two summits, one skyline](../two-summits/) changes the pass while keeping observations fixed. Here we hold the pass fixed too. [Planar mountain passes](../mountain-passes/) leads to the separate problem of reading a pass from an area survey on a disc.

These are mathematical hills. The spot readings assume ideal precision. No route on a real fell is assessed.

Lawrence Rowland posed the original question and directed the work. ChatGPT developed the proofs, exposition, illustrations and code. The [verification guide](verification.md) separates general results from constructions and identifies the written arguments outside Lean. No claim of priority is made.
