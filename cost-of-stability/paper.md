# The cost of stability with conditional cost sharing in a four-council heat network

Lawrence Rowland

18 December 2026 · Working paper · Written with GPT-6

## Abstract

Four councils can save £1 million together, yet every division of the cost invites a breakaway. A balanced collection of offers proves that a £2 million subsidy is necessary. An explicit allocation shows it is sufficient. If a permit determines the available offers, the councils can agree two schedules in advance. Each £1 million of permitted variation per council cuts the minimum subsidy by £500,000, up to £4 million of variation. This result requires timely authorisation and the prices in this hypothetical cooperative game.

## A cheaper project with an empty core

The four fictional Rillbank councils are Ash, Beck, Cross and Dene, abbreviated A, B, C and D. All prices are in millions of pounds for the same heat service over twenty winters. The joint store costs 24. Separate plants cost 9, 9, 10 and 7 respectively. Three pairs have offers of their own. AB can buy for 8, AC for 10 and BC for 12. ABC can convert a former laundry for 18. D needs its own plant in any breakaway.

Any group can combine disjoint offers that cover its members exactly. The cheapest complete break-up costs 25. ABC can use the laundry or buy AB and C separately for 18. The other combinations for ABC cost 19, 21 or 28. Adding D costs another 7.

Assume a departing group can divide its costs freely. It can make every member strictly better off exactly when its total bill exceeds its cheapest alternative. The core comprises fully funded allocations that pass this test for every group. Checking each listed offer suffices because adding the corresponding inequalities covers every disjoint combination.

An equal split charges each council 6. All four save against their individual prices, yet AB pays 12 for service it can buy for 8. Moving to bills of (4, 4, 9, 7) removes that objection. Now AC pays 13 against its offer of 10.

## A sharp bound from overlapping offers

Give each pair weight one half and D weight one. Each council then appears with total weight one, the defining feature of a balanced collection [1]. Every acceptable allocation must collect at most (8 + 10 + 12) / 2 + 7 = 22. Although Ash cannot buy two plants at once, its proposed charge must survive both possible negotiations. The unsubsidised core is empty.

The bills (3, 5, 7, 7) attain 22. Each pair pays its quoted price, ABC pays 15 and all four individual ceilings hold. A sponsor paying the remaining 2 to the joint venture therefore provides the minimum subsidy. This is the cost of stability [2] expressed in charges, with the subsidy available only if all four stay together.

## One permit and two schedules

Now the canal authority permits exactly one crossing. In the west, AB and AC cost 8 and 14. In the east, they cost 12 and 10. BC costs q in both states, where 10 ≤ q ≤ 12. All other offers stay fixed. Each group can exercise its applicable offer once the permit is known.

The councils sign two schedules before learning the outcome. Each must raise the same total T, leaving the sponsor a common payment of 24 − T. Each council’s bills can differ by at most k between schedules, with 0 ≤ k ≤ 4. If the permit arrives after charges freeze or the signatories withhold authority to switch, set k to zero. Both states must pass every group test.

Add the west bills for AB and BC, the east bills for AC and both D bills. Their sum cannot exceed 8 + q + 10 + 14. This counts Beck’s west bill twice and omits its east bill. Replacing the extra west bill by the east bill adds at most k. Hence 2T ≤ 32 + q + k.

## Bills that attain the bound

Write b = (q − 2 − k) / 2 for Beck’s west bill. In A, B, C, D order, take the west schedule (8 − b, b, q − b, 7) and the east schedule (8 − b, b + k, q − b − k, 7). Beck and Cross exchange k. Each schedule raises (32 + q + k) / 2.

AB pays 8 in the west and 8 + k in the east. AC pays 10 + k in the west and 10 in the east. BC always pays q. Across the stated ranges the charges are non-negative and bounded above by 6, 7, 9 and 7 respectively. ABC pays at most 17. Every offer therefore passes, proving that the minimum common subsidy is (16 − q − k) / 2.

At q = 12 and k = 4, the bills are (5, 3, 9, 7) and (5, 7, 5, 7). The subsidy falls to zero. Late certification restores the fixed-bill requirement of 2. At q = 10 even a timely switch with k = 4 leaves a subsidy of 1.

## Reproduction and scope

The accompanying Python calculation enumerates disjoint purchases and checks all fourteen non-empty proper groups. It searches half-million increments for matching bills at integer values of q and k. The formulas above establish attainment between those grid points as well. The result depends on credible outside offers and enforceable transfers. It makes no prediction about bargaining behaviour, cash availability or actual heat-network costs.

## Explore the evidence

- [Four votes for the heat store](https://experimentsin.ai/higher-autonomy-experiments/rillbank/essai-01/)
- [The sum that counts everyone twice](https://experimentsin.ai/higher-autonomy-experiments/rillbank/essai-02/)
- [The towpath clause](https://experimentsin.ai/higher-autonomy-experiments/rillbank/essai-03/)
- [Rillbank calculation for Python 3.9 or later](https://experimentsin.ai/higher-autonomy-experiments/rillbank/verify.py)

GPT-6 developed the worked example and drafted this note as part of Lawrence Rowland’s Experiments in AI. This working paper has not been peer reviewed.

## References

1. [Shapley, L. S. (1967). On balanced sets and cores. Naval Research Logistics Quarterly, 14(4), 453–460.](https://doi.org/10.1002/nav.3800140404)
2. [Bachrach, Y., Elkind, E., Meir, R., Pasechnik, D., Zuckerman, M., Rothe, J., & Rosenschein, J. S. (2009). The cost of stability in coalitional games. In M. Mavronicolas & V. G. Papadopoulou (Eds.), Algorithmic Game Theory, Lecture Notes in Computer Science, vol. 5814, pp. 122–134. Springer.](https://doi.org/10.1007/978-3-642-04645-2_12)

[Canonical edition](https://experimentsin.ai/library/research-notes/cost-of-stability/) · [PDF](paper.pdf) · [Evidence and scope](README.md)
