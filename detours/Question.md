# How fast can detours grow?

**Question as first recorded, 26 December 2026.** The skyline can conceal the gradient. The height distribution can conceal the pass. Even knowing the pass can conceal whether you can walk across. Even knowing whether you can walk across can conceal how far you must walk.

Two summits. You know the pass height. How fast can the shortest detour grow as the water creeps up to that height? Can mountains with the same measurements have different rates? Must an impossible finite crossing leave an enormous patch of almost flat ground? And how could moving the observer help tell which ridge supplies a piece of the skyline?

Lawrence Rowland asked for the distance and flatness questions to be pursued together and for the Patterdale experiment. The title captures a route choice familiar to mountain marathon teams. How much further is it worth going to save a climb?

## Inputs and prediction before new proof work

The initial lead was sketched in the conversation before the review, so that comparison is retrospective. Use the [published square and crossing conventions](https://github.com/lawrencerowland/papers/blob/c16ed5da55b4c6ff6003a1f139bcd80c8ad72e89/which-hill/paper.md#p10), maps on a compact square smooth through the edges, with only the two marked summits. Pages 13–21 specify observations, lengths and the earlier one-sided estimate. For the observation experiment see the [angular envelope](https://github.com/lawrencerowland/papers/blob/c16ed5da55b4c6ff6003a1f139bcd80c8ad72e89/skyline/paper.md) and its separate gridded calculation.

For a single terrain f let s be the supremum of route floors. At clearance d > 0, use the infimum of horizontal map lengths over continuous summit-to-summit routes staying at height at least s − d. Endpoints and mountains stay fixed as d shrinks. The working prediction is slower growth than every inverse power, with very different possible rates even at one fixed record. A two-sided height band of area O(r^α) at s for any α > 0 should force some finite route at height at least s. Compare the two ridges giving the skyline at the mapped Patterdale stop under changes of eye position. Distinguish tracking points from recomputing the maximum. The source is terrain data, not a field photograph or a safety judgement.

## Reading check before the formal work

A fresh AI reader given only the questions and source passages proposed these tests.

* From (−1,−1) to (1,1), raise water across the lowest point of the diagonal. If only the two-edge route via (−1,1) survives, the Euclidean comparison jumps from 2√2 to 4 km. The sum of coordinate changes gives 4 km throughout. Use the latter as in the source. Touching water counts. We compare orders and boundedness, where the two rulers agree. The example compares two routes, without purporting to be the whole landscape.
* The numbers min(n,1/√d) stay bounded separately for each n. Their supremum over n grows like 1/√d. A single landscape must keep working as d tends to zero. For the comparison we fix the observations before choosing the different landscapes.
* A band of area √r on the lower side has vanishing area but a divergent inverse square-root moment. A positive-area plateau is a much stronger prediction. Our proposed criterion counts both sides and includes equality. Failure to finish in finite length does not exclude a continuous path.
* At ranges 1 and 2 km and elevations 200 and 300 m, the two ridges tie for an eye at 100 m. At 90 m the near one wins and at 110 m the far one wins. Merely tracking the initially visible point misses the switch. Use the full horizon again at each eye.

## A follow-up on 26 December

If a small rise in water suddenly shuts a shortcut, does the height distribution have to reveal the exact height where this happens? Could one fixed survey reproduce the order of every hill’s shortest-distance curve all the way up to the pass?

Use the same source passages and maps. A jump at t means a finite walk staying at t or above has length D, yet every walk staying strictly above t needs more than D + η for some η > 0. Consider 0 < t < s. The proposed conclusion is that all those heights lie in a single null set specified by the area law. The idea of using small dry perimeters to test this prediction came before review. The comparison is retrospective.

A fresh AI reader given the follow-up question and conventions distinguished finding the actual closures from flagging candidate heights. If a survey flags 300 and 500 m, one hill could hypothetically jump from 4 to 12 km at 300 m and another at 500 m. The list would succeed as a warning and fail as a reconstruction. Both examples would still agree to within a factor of three. To rule out even a fixed multiplicative comparison near the pass we would need arbitrarily large ratios, with both endpoints fixed and the survey chosen before the hill.

## Would continuity change the answer?

Before extending the proofs, we asked the question reader to distinguish coverage by one survey from coverage by one comparator. A bounded and an unbounded continuous distance could hypothetically occur on two hills with one shared survey. One survey would then cover both curves, while no single comparator could. The suggested inverse power in this thought experiment is ruled out for an actual smooth hill by the first result. A logarithm gives the same distinction. The reader pointed out that the size of a collection of surveys must be specified.

We now allow countably many prescribed height laws. A different hill from any of them may be chosen to match each test terrain. The pass stays at 400 m. The two comparison factors and starting clearance may depend on both hills. Our prediction is that even this will fail for some hill with a continuous distance curve below the pass. The idea of testing rapid continuous increases by small squares came before this additional reading. We will distinguish a proof for abstract target functions from their realisation as actual hills.

## Can we decide in advance which readings to ignore?

Before further proof work on the same question, consider the intervals between the stated marks dₙ, n ≥ 33. Can one record imitate any given smooth hill outside a vanishing fraction of these bands? What if we choose which readings to keep before we see the hills?

A fresh AI reader suggested keeping a single comparison hill fixed even across different targets, and measuring either additive or relative error. Their schematic example has two curves growing from 2ⁿ to 2ⁿ⁺¹ in a band. Moving that increase from the last third to the first third in just one band per dyadic block can double the midpoint cost there, despite agreement at both ends. Each target has a sparse exceptional set. Any fixed density-one selection misses some such target’s changes infinitely often. This illustrates the quantifiers only. The exponential rates would violate the smooth growth bound and a factor of two is still a bounded comparison.

We mean one fixed reference survey. Targets are arbitrary. The imitation can depend on the target, then stays fixed. We predict bounded factors throughout all but o(N) of the first N whole bands. In contrast, preselect any floor readings retaining positive Lebesgue measure arbitrarily near 400 from below. Even given countably many survey laws, we expect a continuous distance curve that escapes any fixed comparator and any fixed factor on a positive measure of the chosen readings in every tail. This sharpening grew out of the earlier proof and the idea preceded this reading.

The independent statement reader confirmed that comparisons use each hill’s own pass, that even one missed reading spoils the whole band, and that each permitted comparison factor may have its own sparse exceptions. A preselected set need not contain an interval. The disagreement is on an interval meeting it in positive outer measure. A law with no admissible representative supplies no competitor, so include the known reference hill’s law to test a genuine case.

## Which disagreements can occur between alternate marks?

At the fixed marks d₃₃, d₃₅, d₃₇, … suppose two hills agree within a fixed factor. Can the walk be arbitrarily longer on either hill at the intervening readings? For example the reader suggested schematic costs (10, 800, 1000, 2000, 20000) and (10, 20, 1000, 10000, 20000) at marks 33–37. The inside ratios are 40 one way and 5 the other. Those happen to agree exactly at the anchors. Requiring a large discrepancy throughout the closed band would contradict the end checks.

We predict that the total number of requested extra doublings over the first N bands must be o(N), and that every such schedule can occur. The whole schedule and the choice of longer walk in each requested band come first. One fixed pair sharing the reference record should realise them. We seek lower bounds in the prescribed direction at the inside marks, with upper bounds throughout each band. Exact ratios are a separate question. The initial approach using the marked-height theorem preceded this follow-up reading.

The independent declaration reader confirmed that the prescribed lower ratio applies at the interior mark. The ceiling applies on the entire band and the end marks carry their own comparison. As a check on meaning, requesting one extra doubling at powers of two works. Requesting i extra doublings at the same positions i cannot work. The difference between sparse positions and sparse total cost is essential. The paper uses square positions to test this distinction in Lean.

## Can one survey fit a list of walks chosen first?

For the same maps and observations, take a countable list of continuous growth curves on positive clearances. Each is at least 4, increases weakly as clearance shrinks, and grows more slowly than every inverse power. Could they all be explained within fixed factors by one survey?

A fresh question reader suggested 4 and 4(1 + log(1 + 1/d)), where d is in metres. No one hill can fit both because their ratio diverges. Two different terrains sharing one survey might. We predict that the list can come first, then a single survey, then a different fixed hill for each curve. We seek absolute factors, with the starting clearance allowed to depend on the curve. The common survey may depend on the entire list. The idea of retiming the model marks together preceded this reading.

## How much could a finite follow-up survey settle?

Could we add spot heights and even the full dry maps at finitely many test heights other than 400? Could a list of surveys suffice if the distance must diverge more slowly than a chosen benchmark? The finite probe result is retrospective. The slower-growth question grew out of that result and the earlier choice of new contour levels.

A fresh question reader suggested a toy case with one affirmative record all of whose readings are zero and negative cases numbered k differing only at reading k. Any named opposite pair can be separated. No finite list settles the affirmative case. Even an adaptive procedure stopping on the all-zero answers misses a negative case. We mean any finite choices made on a single fixed reference hill, with a second hill free to depend on those choices. All off-pass contours together would identify every height.

For the benchmark question a list of curves is much less flexible than a list of surveys. As a schematic example, log(1/d) and its square both grow more slowly than log(1/d) cubed. One representative curve cannot fit both. One survey admitting different hills might fit both. Choosing different multiples of the first curve as d shrinks could mimic the second curve too. We require a single comparison hill throughout some tail, chosen from any prescribed countable list of area laws. Our prediction is failure even for continuous diverging distances smaller in order than any one chosen divergent benchmark. The benchmark may be irregular.

## What if the surveyor can measure the real gradient?

The question returns to the view from the valley. What if, as well as the original survey, we could measure actual gradients or higher derivatives to arbitrarily good precision? The idea of splicing two smooth surfaces across narrower and narrower strips came before this reading.

A fresh reader distinguished a chosen finite precision from the exact gradient field at every location. With one known summit height the latter determines the map by integration. The reader pictured a straight ridge and an infinitely bending one between common caps, with very shallow surrounding depressions. This is a test of the distinction, without assuming the sketch has the required survey. We ask whether, for a fixed reference, each prescribed finite derivative order and each positive tolerance still allow another hill with the same survey and a different crossing outcome. The other hill can depend on that choice. We also ask for exact agreement of every derivative on any preselected finite collection of survey columns.

The separate declaration reader recovered the following differences from the four statements and definitions alone. A survey may depend on the list of curves. Its comparison hills may depend on the curve and the tolerance, with constants 8 and 74, both 8 for sufficiently large distances. The converse defeats all representatives of previously chosen area laws even under a prescribed divergent benchmark. The finite observation and derivative results use the original reference. Each fixed column eventually agrees exactly, without a common index for all columns. The 265 km budget is an upper bound. Only the specified shallow rays have a depth guarantee. The claims use closed dry sets, and they keep the limiting connected set distinct from a path. This was an AI reading. Independent human review remains open.


## What would actually settle it?

Can we give an exact test for deciding whether a finite walk exists at the 400 m pass? Suppose we have the same idealised survey, together with full dry maps at some chosen levels and a yes or no answer to “Can you get across in at most 265 km?” at some other levels. Can arbitrarily many readings still miss the difference? Does it matter which side of the pass they approach from?

Use the same two-summit setting and definitions from Which hill are you on? on pages 10–21. Dry means at least the stated height. There are no local maxima except the two marked summits at 800 m. The testing levels are arbitrary sets of real heights. We may choose any finite set of north–south lines with their full derivative data and any fixed positive tolerance for finitely many derivatives over the whole map. We compare with the quiet reference which passes the 265 km test at 400. The idea of checking accumulation at 400 comes from the previous result and preceded the independent question reading.

Add a tolerance to each given dry map. For each pair (a,e) the alternative's dry set at floor a may differ from the reference's there on a total area at most e. This compares each pair of maps directly, counting both directions of status change. There may be several pairs at the same floor.

A separate question reader suggested a hypothetical 266 km crossing. A question about finishing in finite length gets a yes. The question with the 265 km budget gets a no. The quiet reference gives a yes to both. The reader also separated absolute allowances from errors relative to the distance to the pass. At 400 − 1/n an allowance of 1/n square kilometres tends to zero, but does not tend to zero faster than the height gap. We use absolute errors.

Before proof, the prediction is that crossing is forced on every matching hill exactly when arbitrarily close and arbitrarily accurate maps occur together, on either side of 400, or the budget questions come arbitrarily close from at or below 400. In the positive case we expect even the 265 km budget to work on every match. In the negative case we seek a single matching hill with no continuous crossing at 400, however small the finite derivative tolerance and however slowly the distances are asked to diverge. The reasoning about levels and the narrow strip preceded the question reading.

The second reader saw only the four new statements and their definitions. They recovered the joint approach of map height and area error, the one-sided fixed budget, and the reference-specific equivalence. When both tests leave a gap, a single alternative matches every tested budget at once. It may depend on the growth benchmark. This is an AI reading. Human review remains open.

## Can a surveyor who chooses at random do better?

Choose the next north–south line or dry map after seeing the previous replies. An entire line with all derivatives counts as one reading. A dry map may be requested at any one height other than 400 m. The initial survey is shared. Can a randomised procedure decide whether there is a finite walk at 400 m on each admissible hill with these observations?

The deterministic observation on page 42 and the idea of using the converging sequence preceded this reading. A fresh AI reader separated guaranteed success within a common number of readings from a probability of success of at least 95% on each hill, with no common limit. If the first reading gives n and the next readings reveal one of n bits, computing parity can always finish yet require more readings than any fixed cap.

We ask for a correct finite answer on each fixed hill with probability strictly above one half. The hill is chosen before the random seed. The success margin may depend on the hill. Failure to return a verdict counts against success. Each seed can determine all later choices using the readings. Assume measurable verdict events when speaking of probability. The question is finite length, with no specified length limit. We predict that even this standard cannot be met. If the surveyor announces a finite walk with probability p on the reference, a single other hill with no continuous walk should elicit the same announcement with probability arbitrarily close to p from below or higher.

A second AI reader reconstructed the formal statements from the declarations and definitions alone. A single sequence can precede even the survey rule. For each fixed rule and finite step count, the output, including a timeout, eventually agrees at each starting state. The cutoff may vary with that state. For any target below the reference probability of an answer there is a set of seeds exceeding that target on which the answer persists throughout one common tail. In Lean the lower bound also works with outer measure. For a probability interpretation take measurable verdict events, as in the paper. A fair guess achieves the worst-case bound. This concerns success on every hill individually and allows nontermination. The reader spotted that the reference crossing originally appeared in only one branch of the final disjunction. We moved it outside and the reader checked the revised scope. Independent human review remains open.

## What if we count every dip?

Use the same source and two marked summits. Pages 10–14 of Which hill are you on? give 800 minus the pass as the infimum of total descent, using the supremum of downward sums over all finite partitions. The walking ruler here adds absolute horizontal changes on both axes.

A fresh AI reader distinguished charging for descent as part of the objective from putting a limit on the sum of all drops. Suppose the pass is 500 m, with one extra metre allowed. The short route 800, 600, 610, 500, 800 meets the floor but spends 310 m. A longer route 800, 499.5, 800 spends 300.5 m and meets the 301 m limit. The levels are monotone between entries. The example compares possible readings without asserting these are the only routes on a smooth terrain.

For a fixed smooth hill, choose a single walk with total descent at most 800 minus the pass plus a positive allowance δ. This forces the usual floor automatically. Minimise the map distance among such walks. As δ tends to zero, does this stricter distance still grow more slowly than every inverse power? Does one common slower rate bound all the hills?

The answer we expect is yes to the first and no to the second. The idea of using a slight auxiliary tilt and counting contacts of a directional derivative came before this reading. There is no independent requirement of remaining at the exact pass height, and the tilt is not used to alter the survey or the final descent bill.

**What the declarations say.** A second AI reader recovered the minimum under the published partition definition, the uniform shortening of arbitrary feasible trips and the two growth limits. They correctly distinguished the fixed survey from arbitrary surveys and the depth restriction on the exterior views. The replacement route can differ from the starting one. The first lower bound uses a hill on which no walk quite achieves the pass.

## A short crossing right at the pass

Suppose one route of uniformly bounded map length actually stays at 400 m or higher. Can the walk on which we count every dip still grow faster than any proposed subpower rate as the extra descent allowed dwindles? The short route and the budgeted route need not coincide. The target comes first, then one hill, then all sufficiently small positive allowances. The aim is one length bound for all the short routes. We would like to retain the same survey record.

A fresh AI reader separated this from taking different hills at each allowance. Set t = log(1/δ). For the hypothetical profiles 4 + min(n,t) against √t, choosing n ≥ t gives unbounded ratios, whereas each fixed n gives ratio tending to zero. This only tests the order of choices. We intend a limit of infinity, not merely a large subsequence. The idea of reducing the ridge swing to leave room for a fixed crossing came before the reading. The source is the fixed-floor and simultaneous-walk question in Which hill are you on?, especially pp. 37–38, together with the previous question.

## What if we know every shortest dry distance too?

Can two smooth hills on the square with the same two summit positions and heights, 400 m pass, height law in every column and exterior silhouettes also agree on the shortest dry distance at every water level, while their minimum distances under the every-dip constraint behave quite differently? We intend to compare every distance budget for a dry walk at every real level, including 400, so no convention about the infimum of an empty set is needed.

A fresh AI question reader contrasted 800, 500, 550, 400, 800 m. Charging just the greatest loss gives 400 m. Counting every drop gives 450 m. With an extra 25 m only the first reading allows this walk. They correctly pointed out that a fixed hill cannot beat all subpower rates at once. We aim for one reference hill and one finite walk chosen even before the rate. Then choose any real function R such that δ^p R(δ) tends to zero on approach from above for each p>0. No monotonicity. For this R seek a second fixed hill beating C(1+|R(δ)|) for every C eventually, with the short walk on the first still dry all the way on the second. The idea of using two common bends to recover all dry distances came before the independent reading.

## Can a random survey tell whether the descent bill is attainable?

Allow all the observations immediately above, a shared dry route and the same adaptive choices as in the random survey question. Can any such rule finish with the right answer more than half the time on every hill to “is a finite walk possible for 400 m of total descent?” The infimum alone cannot answer this. A fresh AI reader noted a family of costs 400 + 1/n for positive integers n and no walk costing 400 or less would give yes for the infimum and no for attainment. We count only a correct finite return. A guarantee above one half can have a different margin on each terrain. The comparison hill cannot depend on the seed. We also check whether impossibility at equality extends even to arbitrary continuous walks, which need not be rectifiable.


**What the declarations say.** A separate AI reader recovered the single reference walk chosen before R and used on every hill. It costs at most 400 m on the reference (hence exactly 400 m by the pass) and stays at or above 400 m everywhere on the others. They recovered agreement of existence at every dry level and duration, with no assertion that the routes coincide in general. No continuous walk on any of the comparison hills meets that bill. Each fixed one eventually exceeds every multiple of the chosen rate plus one, with thresholds depending on that hill and multiple. The reference and the sequence provide the promised cases. The reader identified the fixed-column and finite-order limits, and the exceptions on depth and on the exact 400 m dry set.

The reader also recovered the order of terrain, instrument and seed choices. If the reference success exceeds a half, every sufficiently late alternative has success strictly below a half. A non-return does not count as a correct answer. For probabilities assume measurable outcomes. The formal statement only requires measurable false returns on the comparison sequence, allowing an outer measure on the reference. The common dry-distance table can be built into the survey rule because it is identical on every input. Its domain consists of all pairs of floor and distance. A full height profile along the given walk would be different data.

The partition definition itself is tested in `Descent.Check.sample` on three continuous height profiles with straight segments and exact bills 310, 300.5 and 450 metres. The second profile may wait at its low point. Independent human review remains open.

## Every patch of the dry map, through the pass

Strengthen the distance table to knowledge of the complete dry sets at every height up to and including 400 m. In particular the full height field clipped at 400 m agrees point by point. Retain the square, the two and only two relative local maxima at the marked 800 m summits, pass 400 m, the area law, every vertical column law and the exterior views specified above. Source conventions are the same as the preceding two questions.

Can the distance needed to approach the minimum total descent still grow faster than a given subpower rate on one smooth hill, while another has a fixed walk attaining the minimum? We want a limit to infinity relative to 1+|R(δ)| and finite feasible walks at every positive allowance. The comparison here allows both hills to depend on R. They stay fixed once R is chosen. We ask again for impossibility even for an arbitrary continuous walk on the second hill at equality. The earlier single-reference question and its result remain separate.

A fresh AI question reader distinguished a strict comparison from a divergent ratio. If R(δ) = log(1/δ) and the hypothetical distance is 2(1+|R(δ)|), the distance eventually beats 1+|R(δ)| but the ratio stays at two. We intend the stronger reading. The idea of moving a narrow high part of the ridge over a broad shoulder, preserving the whole lower map, came before this reading. This question is an extension of the walking question, not an additional field observation.

The second AI reader saw the statements and definitions alone. They recovered a single route and clock before R, then a reference and comparison sequence after R. The limit is for each fixed comparison as the excess allowance goes to zero. The whole lower map agrees. A fixed north–south line agrees eventually, with the cutoff allowed to depend on the line. Exterior hit or miss data agree on all rays, first contact on the specified rays only. The survey theorem allows exact maps at 400. It rules out better than half success throughout the family. A known pair may be distinguishable. Only a finite return can win.

The same reader recovered the distinction between a dry route at 400 and a route spending only 400 on total descent. Both profiles in the separating case above pass the floor test. Only one passes the bill. The constructed hills in `all_dry` witness consistency of the full hypotheses. Exact route equality for the floor condition follows immediately from the common dry sets through 400 and the absence of any route above 400. Agreement of Euclidean shortest dry distances follows in writing for this version. Independent human review is open.

## What if climbing is given a price?

The distinction between a cap and a penalty was raised in the first reading of the every-dip question. S. W. Cheng and J. Jin, [Shortest paths on polyhedral surfaces and terrains](https://doi.org/10.1145/2591796.2591821), STOC 2014, pp. 373–382, consider weighted length and total ascent on polyhedral terrains. Retain our smooth setting, horizontal ruler, partition definition and equal summit heights. Add to the map distance a charge of λ km per metre of total climb, λ > 0. How quickly can the *map distance of the cheapest walks* grow as λ tends to infinity? Can the same dry walks still hide an arbitrarily large discrepancy? We intend every minimiser, allowing ties. Any proposed benchmark R now obeys R(λ)/λ^p → 0 for every p > 0. A benchmark comes first, then two hills, then the limit in λ.

A fresh AI question reader proposed a rival reading in which a hard cap can always be tuned to mimic the exchange rate or vice versa. Take three hypothetical (km, metres) pairs (1,12), (4,11), (5,10). An 11 m cap picks the middle. At λ=2 the other two tie at 25, the middle costs 26 and no positive price selects it. The numbers are about three abstract choices. They place no requirements on the distance between our two summits. The reduction to the hard-cap estimate was anticipated before this reading.

A different AI reader of just the declarations recovered the objective d + λb, the fixed pair after R, the quantifier over every tie, and the distinction between map distance, raw cost and cost above λ(800 − s). The charged quantity b counts every drop. Since endpoint heights agree, the same upward sum occurs on every partition. The minimisers are tight in both budgets. The pair theorem by itself makes no claim of a blocked dry crossing. Both hills used by its proof have a dry crossing at the pass. Lean also checks the three numerical comparisons in `Price.three`. Human review remains open.
