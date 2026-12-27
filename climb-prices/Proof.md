# The price of one more metre

[Read the paper](paper.md) · [Statement file](lean/Claim.lean) · [Review and replay](verification.md)

This guide gives the two constructions in detail. The first uses the sum of absolute coordinate changes. For the second we begin with the same ruler and then count twice as many turns to obtain the stated constants for all rulers together. The numerical example in the paper uses the simultaneous choice $n=\lceil 1/(28\varepsilon)\rceil$.

## The smaller gap on page 2

The examples here and on page 4 use **different hills**. Write $S$ for the smooth step on [page 8](paper.md#p8) and $S[a,b]\,(x)=S((x-a)/(b-a))$. In the 4 km square put

$$
W(x)=799.8+0.01x,\qquad V(x)=W(x)-c(x),
$$

$$
c(x)=-0.05+15.05 S[-1.6,-1.5]\,(x)-4 S[1.2,1.25]\,(x)-11.05 S[1.4,1.5]\,(x).
$$

Here $c(x)$ is the signed depth of a local dip. Total ascent over the trip counts every rise. Join the heights in consecutive rows with $S$ of the fraction of the row interval traversed.

| Northing $y$ in km | Height in metres before tapering |
| ---: | :--- |
| $-2$ | $0$ |
| $-1$ | $800-0.001(x+1)^2$ |
| $-0.90$ | $799.95$ |
| $-0.75$ | $V(x)$ |
| $-0.50$ | $W(x)$ |
| $0$ | $400$ |
| $1$ | $800-0.001(x-1)^2$ |
| $1.35$ | $799.95$ |
| $1.50$ | $V(x)$ |
| $1.75$ | $W(x)$ |
| $2$ | $0$ |

On A take $v=1.50$. On B take $v=-0.75$. Deepen the dip at $v$ by subtracting

$$
4\bigl(S[1.2,1.25]\,(x)-S[1.3,1.35]\,(x)\bigr)\bigl(1-S(100|y-v|)\bigr).
$$

Multiply by $S((2-|x|)/0.4)$ and extend by zero. Flatness at each end of the step makes the height smooth. The only changes lie where $1.2<x<1.35$ and $|y-v|<0.01$. Both heights there lie strictly between 780 and 789. The two strips $[-0.90,-0.50]$ and $[1.35,1.75]$ are translates apart from the deepening. Exchanging them preserves the distribution of heights in every column.

### No extra peaks

The two summit rows each have their one strict maximum. Away from the rows the interpolation is strictly monotone where the endpoints differ. The deepening reinforces the slope on either side of the dip. Where $c>0$ the bank $W$ is a possible vertical maximum, but it increases eastwards there. Where $c<0$ the two rows are on a descent. Where $c=0$ the intervening segment is flat vertically. The horizontal derivative varies by interpolation between $V'$ and $W'=0.01$. Arbitrarily close on the segment there is a point of the same height with nonzero horizontal derivative, hence higher ground arbitrarily close. The taper reinforces the fall away from the summit rows' peaks. See [Shape](lean/Climb/Shape.lean), [Plateau](lean/Climb/Plateau.lean) and [Admissible](lean/Climb/Admissible.lean).

### The four useful walks

Go east on the southern summit row, turn north at $x$, then go west to Q. For $1\le x\le1.5$ this costs $4+2(x-1)$ km. The ascent is 400 m plus the positive part of the rise out of the first dip.

| Turn at $x$ | Distance | Ascent on A | Ascent on B |
| ---: | ---: | ---: | ---: |
| 1.00 | 4.0 km | 415 m | 415 m |
| 1.25 | 4.5 km | 411 m | 415 m |
| 1.35 | 4.7 km | 411 m | 411 m |
| 1.50 | 5.0 km | 400 m | 400 m |

Every path must cross $y=0$ at height at most 400. The last walk attains the pass height. A trip of duration $d$ through a point of abscissa $x$ has $d\ge 2+2|x|$, by counting both coordinates. Thus on A, $d\le4.4$ forces $|x|\le1.20$. On B, $d\le4.6$ forces $|x|\le1.30$. In either case the depth on the first dip row is 15 throughout the accessible columns. Between a visit to that row and a later visit to the bank the walker can change columns. The resulting saving is at most $0.01\times2.6=0.026$ m. Crossing the valley and reaching Q gives a total of at least $400+15-0.026>414$ m. This proves the strict lower bounds. The second and third walks in the table prove the upper bounds for every cap from 411 to 414. The compactness argument on [page 6](paper.md#p6) gives attainment.

For $d\le4.7$ the same calculation gives at least $400+11-0.027>410$ m on either hill. For $4.4\le d\le4.7$ the lower bound on the score after subtracting $400\lambda$ is therefore $4.4+10\lambda$. The smaller of $4+15\lambda$ and $5$ beats it by at least $1/15$ at every positive rate. The statement covers *any* trip of a capped winning duration, even on the other hill. See [barriers](lean/Climb/Barriers.lean) and [prices](lean/Climb/Price.lean).

Every priced winner takes at most 5 km, so $|x|\le1.5$. Visiting the northern patch would require $x>1.2$ and $y>1.49$ at the same time and thus more than 5 km. A visitor to the southern patch takes at least 4.4 km and has to rise from below 789 to the bank at height at least 799.785 before descending to the valley and rising to Q. The same price comparison excludes this visitor. Winners on each map keep identical heights and cost on the other. The two minima agree, and so do all ties.

### Cameras and the lower map

Clipping at 400 m leaves identical heights, hence identical dry sets at every threshold up to 400. For the silhouette test fill each hill vertically down to zero. In each exchanged strip use the rectangle bounded by its two outer rows and $x=\pm1.6$. The boundary heights are common and at least 799.78. For an exterior eye of height between 0 and 800 m, a segment from a disputed point reaches this boundary before leaving the square. At least 0.25 km of the horizontal distance remains. If the eye is at most 6 km from the point, this is at least $0.25/6$ of the distance. If it is further away, the fraction is at least $1-4\sqrt{2}/6>0.25/6$. The segment at the boundary is therefore at or below $800-11(0.25/6)<799.78$. It hits the common solid first.

For a silhouette from any exterior eye, follow the line from a disputed point in the direction of nonincreasing height. It hits the common base or the high boundary. If this direction points back towards the eye, the boundary is reached before the eye. The [formal screen argument](lean/Climb/Images.lean) uses [the earlier camera definitions](../which-hill/lean/Water/Shield.lean). With nonnegative eye height it also gives equal first contacts for rays descending at most one metre per map kilometre or for an eye whose height in metres does not exceed its distance in map kilometres from the square.

## The arbitrarily large gap on pages 3–8

For every K > 0 and every δ > 0 there are two smooth hills A and B in the original square with the original summits and pass. The height maps differ by less than δ everywhere. The full surveys agree, including all heights clipped at 400 m. Every winning trip at every positive price agrees, down to its height at each time. Both shortest distances at exactly 412 m are finite and attained. A needs at most 8.2 km. B needs more than K times A. The pair may depend on the target ratio. The first argument uses the coordinate sum. Below we prove a stronger simultaneous result, including ordinary Euclidean map distance.

Here is the construction. Write $S$ for the usual smooth unit step and $S[a,b]\,(t)$ for $S((t-a)/(b-a))$. Number the seven successive intervals with endpoints

    0, .10, .20, .25, .35, .40, .50, .75

from 0 to 6. Write Rj for the corresponding seven steps, and R7 for the step from .75 to 1. On each half of the map let u = −1 in the south, +1 in the north. Write Y = 1+y in the south and Y = 1−y in the north. Y is positive towards the valley.

    w = S[1.2,2](|x|),    v = S(|Y|),    t = 1−(1−w)(1−v).
    p = (x−u)²/10
    H = p+(1−p)R0 + R1 + R2 + R3 + R4 + R5 + R6
    G = 800 − ηH − (400−7η)R7

All Rj are evaluated at t. The high outside screen t = .5 has height 800 − 6η. The pass t = 1 has height 400 before tapering. Along the long sides of each layer where |x| ≤ 1.2, t is independent of x.

In the south take C(t) = .4(1−cos(2π(n+1)R3(t))). In the north take C = 0. The opening is the undepressed line x = C on the valley side. Write

    L(s) = 1 − S[0,.0025](s²)
    W = 1 − L(x−C) S[0,1/15](Y)
    m = L(x) S[0,1/15](−Y) on the boosted side, zero on the other.
    D = (12−100η)(R1−R5)² + η(150−100m)(R2−R4)
    h = G − W D (1 − η R5 Y (1−x²/8)).

Boost the south for A and the north for B. Multiply by the edge taper S((2−|x|)/.4) S((2−|y|)/.4). Take 0 < η ≤ .0001. We choose its exact value below. Smooth global formula before tapering is the sum of the two local formulas evaluated at y+1 and 1−y, minus 400. The inactive term is exactly 400. The steps in absolute values can be written as sums of the two signed ramps.

## Why this works

The two maps can differ only behind a summit, where |x| < .05, Y < −1/15 and .2 < t < .4. On these patches W = 1 and R5 = 0. The unboosted height is identical on the two halves, and reflection of the back strips preserves every column law. The changes are at most 100η. Both heights there lie between 780 and 789. The rectangle with |x| ≤ 1.6 and |Y| ≤ .5 has common boundary heights at least 800−7η since .5 ≤ t ≤ .75 there. The existing straight-ray screen proof applies directly. Thus the entire lower map, exterior silhouettes and specified first contacts agree.

G strictly decreases with t at fixed x, and falls with increasing p at t < .1. The taper acts only outside the ring. At Y = 0 move x towards u. Elsewhere off the trench move Y towards 0, or x inward where necessary. In the ring, if 0 < W < 1, moving x towards C at fixed Y increases height. For t > .4 the exit factor reinforces that motion since C = 0. At W = 0 follow the opening slightly inward. For W = 1 and t ≤ .35 move slightly inwards, holding x fixed if Y ≠ 0. The shelf height G−D strictly decreases outward through that interval. If Y = 0 move x inward. At .35 < t ≤ .4 move outwards instead. The rising shelf gains at least 49η per unit of R4. Just beyond .4 the gain from R5 is more than the tilt can undo. In all such comparisons moving into the opening can only help. At the lip t = .5 the depth dies quadratically as (1−R5)² while the gain from moving slightly inward is η(1−R5). This rules out a spurious ring of summits. Finally at .4 < t < .5 and W = 1 move on the level t to increase Y(1−x²/8) towards the opening. In the flat central strip decrease |x| for positive Y and increase |x| for negative Y. On the side arcs increase Y while decreasing |x| for Y ≥ 0 or increasing |x| for Y < 0, using continuity and strict increase of w and v in the magnitudes. At |x| = 1.2, Y < 0 the same outward motion works. Thus the two marked peaks are the only local maxima.

Every crossing visits y = 0 at height at most 400. A common walk goes from P to x = 0 on the summit row, follows the opening through both halves, then goes along the summit row to Q. It descends monotonically to 400 and rises monotonically back to 800. As R3 rises from 0 to 1 the total change of the phase is 2π(n+1). Since cosine is 1-Lipschitz, the length is at most 4 + .8π(n+1), hence at most M = 4 + 3(n+1). This proves pass attainment and a common walk with a 400 m bill.

A second common trip heads east to x = −.5, goes straight to Y = .5, then to x = 0 on that row and straight through the valley and up the north opening, finishing on the summit row to Q. Its length is 4. Its bill is at most 412+100η. On A a third trip reaches x = 0, walks backwards to Y = −.5, traces the three remaining sides to Y = .5 via x = 1.6, rejoins the same final route and costs at most 412. Length 8.2. To bound either trench bill, write D = U−V with the increasing part U = (12−100η)R1² + η(150−100m)R2 along the fixed column (m = 0 or 1 while active), and V the corresponding increasing terms 2R5−R5² and R4. Along the outward crossing the total positive variation of D times the exit factor is at most (1+η) max U + 13η. The exit factor changes monotonically by at most η. The two maxima of U are 12+50η and 12−50η. G contributes just the underlying descent. Changes along the bypass cost at most a few further η because t is monotone on each of four straight segments inside [.5,.75].

Any trip visiting a changed point has length at least 4 + 2/15. It must incur at least 412−106η by crossing the high screen and then the valley, or the same in reverse order on the north side. Compare with the two common trips. Choose η with η M ≤ .006. At a price λ ≤ M/10, the direct trip is strictly cheaper since 206η λ ≤ .1236 < 2/15. At a price above M/10, the 400 m trip is strictly cheaper since a trip entering a changed patch must pay for at least 410 m. Thus every winner avoids all changes, and the two complete records agree including ties.

On B any trip with a bill strictly below 412+44η at .25 ≤ t ≤ .35 in the southern ring must lie inside the opening. Otherwise it falls to at most 800−(12+50η) before reaching 800−6η and then at most 400, which forces a bill of at least 412+44η. Take successive passages of R3(t) through (k+1)/(2(n+1)), k = 0,…,n. The opening alternates between x = 0 and .8, and every feasible walker stays within .05 of its centre. The distance is at least .7n. Take n sufficiently large, fix M, then shrink η. The least feasible times exist by compactness. The same argument gives a quantitative result.

## How fast does the uncertainty grow?

Let 0 < ε ≤ .001 m. Set η = ε/40 and n = ⌈1/(14ε)⌉. Then M ≤ 10 + 3/(14ε) and η M ≤ .006. The very same two hills work throughout the whole interval [412,412+ε], because 412+ε < 412+44η. The heights differ by at most 2.5ε. On A the minimum distance is at most 8.2 km. On B it is at least .05/ε km. For the fixed-cap claim take ε small enough that 2.5ε < δ and .05/ε > 8.2 K.

Conversely the extra-allowance theorem applies to any such pair with a trip of at most 8.2 km at 412 m on A. On B there is a trip of at most 8.2 + 50.4/ε km at 412+ε m. Thus for this worst-case problem the order 1/ε is sharp. The constants need not be optimal. The conclusion concerns a class of landscapes, with no common bound on how quickly their slopes may change. On each fixed pair there is already a finite 400 m walk.

The millimetres here quantify a limiting argument. No field measurement is involved. The construction imposes no constraint on the steepness of the carved channels.

## The same hills for every ruler with the symmetries of the square

Take a norm N, unchanged by either coordinate sign change or by swapping the axes, with N(1,0)=1. This includes ordinary straight-line distance. Put L=N(1,1). By reflection and convexity, each absolute coordinate is at most N(x,y), which is in turn at most |x|+|y|. Taking the average of (|x|,|y|) and its coordinate swap gives 2N(x,y) ≥ L(|x|+|y|). In particular 1 ≤ L ≤ 2. All open-route upper bounds continue to hold. All the bills are unchanged. For existence, normalise time to [0,1] and use pointwise compactness of maps into the closed square. The endpoints, speed constraint and every finite partition inequality are closed conditions. Projecting off the compact space of paths gives a closed set of feasible duration–allowance pairs. Truncating to a rectangle containing all candidates cheaper than one given walk yields a minimum for each positive price and for each feasible cap.

The potentially dangerous change is a cheap diagonal through a modified patch. We need a new comparison walk on both maps. Travel diagonally from P to the origin. In parameter z from 0 to 1 the coordinates are (z−1,z−1). While the trench is active x ≤ −.5, so W = 1. The baseline G decreases. The exit factor F stays between zero and one and decreases, because z(1−(z−1)²/8) increases. For two times s ≤ t,

    D(t)F(t)−D(s)F(s) ≤ (D(t)−D(s))F(t) ≤ U(t)−U(s).

Thus the entire bill including the diagonal is at most 412+50η. Go north to (0,.75), then straight to Q. Both legs are uphill. On the final segment Y ≤ .25, so S(Y) < .1 and the trench is absent. The total length is at most

    L + .75 + N(1,.25) ≤ 1.5 + 1.25L = D₀.

For a changed point on the south back strip, S(1/3) < .2 forces y < −4/3. Write u for the distance to that point from P. Then u ≥ .95. The second leg has vertical span at least 7/3 and horizontal span at least 2−u. The whole trip therefore has length at least both

    .95 + 7/3    and    u + (L/2)(2−u+7/3) ≥ .95 + (203/120)L.

The north case reverses the roles of P and Q. The maximum of these affine lower bounds is at least D₀+.055 for every L from 1 to 2. The bill at a changed point remains at least 412−106η. When ηM ≤ .003, the price comparison works as before since 156η M/10 ≤ .0468 < .055.

Now count every half turn, using indices 1 through 2n+1 out of 2(n+1). Every ruler bounds horizontal motion from below, so B needs at least 1.4n. Set η = ε/40, n = ⌈1/(28ε)⌉. Then M ≤ 10+3/(28ε), ηM ≤ .003, and 1.4n ≥ .05/ε. One pair therefore works for every ruler simultaneously. The corresponding upper estimate uses the direct endpoint distance 2L in place of 4, giving 8.2+12(8.2−2L)/ε.

More generally, the comparison in the upper estimate only uses lower bounds on time and bill, the ability to enlarge any feasible allowance, an attained least time at feasible allowances, and one competitive offer per positive price. It applies to nonconvex sets of offers. The elementary bound under those hypotheses is stated in full in the theorem tradeoff.

## How small is the edit?

The comparison across all rulers uses the same terrain formula at every scale, with different numbers of bends. There is one smooth function J on the whole plane such that f−g = εJ. Indeed a difference between charts is zero off the two back patches. On a patch W = 1 and R5 = 0, so subtracting the formulas leaves precisely the boost term, with opposite signs in the two halves. Its only dependence on the construction parameters is a factor η = ε/40. Equivalently, take the difference of the smooth formulas with k = 0 and η = 1, divided by 40. Those auxiliary formulas are used only to define J.

For any prescribed finite m, compactness of the frame bounds the norms of the first m derivatives of J, including order zero, by some C. With εC smaller than the desired tolerance, the two maps agree to that tolerance in every order through m. This controls differences. The underlying terrains have no common bound on their derivatives. No single fixed landscape has been compared with alternatives at every scale.

## Which test recovers the answer?

For any continuous nondecreasing function φ of the ascent c, consider d+φ(c). A winner exists. Indeed compactness of the frame bounds the gradient, so at unit speed every actual ascent is at most a fixed constant times the duration. Among trips costing no more than a known candidate, d is bounded since φ(c) ≥ φ(0). Excess declared budget can be removed without raising the fee. Project the closed records onto this bounded rectangle and minimise. A winner at a flat fee can have a declared allowance exceeding its actual climb. All such winning allowances and journeys are included.

Write D(b) for the least duration with total ascent at most b. Consider the waiver of the first b metres, with penalty λ per excess metre. Write V(b,λ) for the minimum of d + λ max(c−b,0). For every positive λ a feasible walk of duration d within b gives V(b,λ) ≤ d. Conversely suppose V(b,λ) ≤ d at all positive λ. Given any u > 0, choose λ = (|d|+1)/u. The winner takes time at most d and spends at most b+u. Waiting at the finish makes its duration d. Let u tend to zero in the closed feasible set to recover (d,b). This also proves that V is unbounded if no walk is feasible. At every feasible cap,

    D(b) = sup over λ > 0 of V(b,λ).

This does not require a finite rate at which the supremum is attained.

## What can a bounded set of prices miss?

Put a = 412−106η, z = 412+50η. If φ(z)−φ(a) < .055 the quick route beats every trip visiting a changed point. If φ(a)−φ(400) ≥ M the common 400 m route beats all of them. Thus all winners agree for the following two classes of continuous nondecreasing fees.

* Every fee with increments bounded by (.01/ε) times the increase in climb, since (.01/ε)(z−a) = .039. This covers all waivers, at rates between zero and .01/ε inclusive.
* Every fee concave on the nonnegative half-line. If the second test fails, the rise from a to z is at most (z−a) M/(a−400) < 156η M/10 ≤ .0468, by the decreasing slopes of consecutive chords. This covers every linear price, however large.

In both cases either set of winners transfers to the other landscape with the same bill. Both minima exist, hence both scores agree and every winning journey transfers, including ties. Since ε can be made small enough to beat any prescribed ceiling R, any factor K and any finite derivative test, even access to all waivers at all rates through R leaves the hard distance unbounded in ratio across pairs.

## Two different price scales

Use the simultaneous pair with 0 < ε ≤ .001. Four offers suffice. On f there is a walk of duration 8.2 with allowance 412. On g any walk spending at most 412+ε takes at least .05/ε. Also g has a common walk at 400 taking at most .12/ε, and a quick walk of at most 4 at 412+1.25ε. Waiting and enlarging the declared budget give these exact pairs. Set the waiver to 412.

1. **Distinguishing the hills.** Through .01/ε the entire winner records agree. From 6.2/ε on, a score at most 8.2 on g would leave at most 6.2 for its penalty because every ruler requires travel of at least 2. Its bill would then be at most 412+ε, forcing a duration of at least .05/ε ≥ 50. Thus V on g exceeds 8.2 while V on f is at most 8.2.
2. **Keeping the winning walker within ε.** At every λ ≤ .03/ε² the quick offer on g scores at most 4 + 1.25λε ≤ 4 + .0375/ε < .05/ε. No walk of the winner's duration could fit the relaxed cap. From .12/ε² on, the common walk limits the score to .12/ε. The excess over 412 is at most .12/(λε) ≤ ε. Every winner therefore takes at least .05/ε.

There is a nonempty interval between 6.2/ε and .03/ε² throughout this range. The two orders are sharp for this varying family. The inequalities bracket transitions and do not identify exact switching prices. They give no uniform threshold at zero excess.
