# Can a pass move almost invisibly?
Provisional question, 25 December 2026. Starting point [the published crossing](https://github.com/lawrencerowland/papers/tree/68de783011094279fcd680d25796d18202364f45/mountain-passes), §§1, 3–4, especially (2). Compare Two summits §§8–9 for disconnected choices.

“Imagine two 1,000 m hills. We lower a lake past their summits, measuring the total dry land at every water level. As the hills slowly change shape, their peaks and pass stay fixed on the map. If the gradient can only change at a fixed, limited rate, how far could the height of the pass continuously move before the area readings must give the change away? Suppose our area readings have a small known error.”

The intended observation is a *single* survey within absolute error δ of every stage at every waterline, area measured as a fraction of the fixed region. This implies pairwise error at most 2δ. A question-only reader distinguished these. For example a 100 ha reading with 1 ha uncertainty admits a continuous change from 99.2 to 100.8 ha at one level, although the endpoints differ by more than 1 ha. That example tests the error convention alone.

Target a quantitative counterpart to the obstruction in Theorem 1, with a matching construction if possible. Compare the change in the best crossing height for a connected family in uniform norm, fixed summits, gradient Lipschitz bound independent of δ, and interior passes separated from the boundary and summit levels. A bound on a continuous sweep need not bound the gap between just two individual terrains. Seek explicit constants, identify which geometric controls are essential and distinguish formal results from conjectures.


## How much would going all the way round tell you?

The visible-outline question goes back to Lawrence’s first sightline question and to [Two summits, one skyline](https://github.com/lawrencerowland/papers/tree/68de783011094279fcd680d25796d18202364f45/two-summits), §§4–13. This is a retrospective comparison. The question developed separately from the continuous family above.

“Can two mountains have exactly the same visible outline, the same summit positions and heights, yet require completely different amounts of descent to walk between their summits?” Now go all the way round the hills, recording what the camera can see, and measure exactly how much land lies above each height.

A fresh AI reader given only that question, the extension and the recollection of the ridge distinguished an apparent 8 m join between 10 m peaks from an actual walkable 8 m crest. A true join allows at most 2 m of compulsory descent. A projected overlap could conceal a fall to 0 m and require 10 m. The zero is an illustration of perspective outside the strictly positive interior model. In the theorem an apparent join is a ray hit. It supplies no path. A depth reading is the first contact with the solid from an exterior camera, at each fixed position and direction. No light, shading, colour or ground access is assumed.

We fix the square, the two 800 m tops and every observation simultaneously for a given family, and vary between hills without requiring a continuous deformation. The height law may depend on the proposed set of answers. The all-round statement is distinct from a survey with a camera vertically over each point or depth at unrestricted elevation. The former trivially reads the height, and cannot leave a hidden pass. A single direction of parallel columns has exact height distributions. Recovering every direction’s column distributions would be a different observation.

The finite adaptive question asks whether the next waterline may be chosen from all earlier exact readings. A preselected list can miss a whole gap. A procedure that chooses its next level after seeing a signal can zoom in. The Lean tree Plan permits the latter, including arbitrary dependence on exact real replies. It gives the surveyor no unqueried reading.


## What about a set of survey directions?

A further question grew out of the all-round result. “How much of the original landscape can you reconstruct from a particular way of observing it? Suppose we can go all the way around two hills and record the skylines. We can also choose directions on a map, draw every straight line parallel to each direction, and have a surveyor tell us how much of each line lies above each height. How many directions do we need before we know how far we have to come down to walk between the two tops? How does this change if the gradient can only change at a fixed rate?”

A question-only AI reader, asked retrospectively after the finite statement had been proved, separated the total lengths from their positions. Two one-metre stretches and one two-metre stretch have the same length at one level and different connectivity. They also flagged two possible readings of descent. Heights 100, 70, 80, 60, 90 on one path give a 40 m fall to its low point and 50 m total downhill. We handle both after minimising over continuous walks. These are separate comparisons. Our constructed best walk falls once then climbs. At that stage equality of the two minima was checked for those examples only.

Directions are chosen in advance and **then** a pair of terrains is constructed. The pair and its common data may change with the list, and with the two chosen pass heights. No prescribed data set is asserted to allow every answer. Exact reconstruction and approximation with a common regularity bound are separate claims. The survey includes the whole chord at each offset. A surveyor who supplied the positions of all points above each level on each line would recover the ground pointwise in just one direction. The challenge ahead is to bound the largest remaining error as the number of directions grows.


## Does counting every dip cost more?

Before formal proof, 26 December. The question grows out of “... yet require completely different amounts of descent to walk between their summits?” If the only local tops on the whole mountain are the two summits, can the best walker always get away with just the fall from their starting summit to the highest available pass, even counting every little dip on the way? Could how rapidly the gradient changes matter?

A fresh question-only AI reader offered two marked routes between 100 m summits. The first goes via 80, 90 and 80 metres and wins on pass height, dropping only 20 m to its low point. The second goes via 75 and wins on total descent, dropping 25 rather than 30 m. The crest at 90 m along the first route need not be a local top of the landscape. At issue is whether a walker free to leave both routes can do better.

The intended comparison is between the infimum of the sum of the downhill increments, allowing all ordered finite partitions, and the starting height minus the supremum of attainable route floors. The target tolerates an arbitrarily small error. Attainment is a separate question. Everyone may roam the whole region. “Local maximum” includes non-strict ones. Use the regularity assumptions from the first mountain-passes theorem where possible.


The infimum question has since been proved in Lean under the assumptions above for the disc, and for the whole Admissible class in the square. The result is not restricted to the particular hills used in the sightline examples. Now ask about equality itself. Can every smooth landscape with exactly two tops be crossed without paying even one millimetre of extra descent, or can every actual walk cost strictly more than the infimum? A corridor that winds back and forth ever faster as it approaches the pass would test the distinction. The intended class is unchanged. Walks at the proposed equality may even have infinite length. No uniform slope or length restriction is being imposed on the walker.

A second question-only reader distinguished one walk for 200 m exactly from a succession costing 200 m plus ½, ¼, ⅛, … mm. They answer no and yes respectively to the exact and the approximation questions in that hypothetical case. Our challenge is to realize the difference in the square model. As a stronger test, could a mountain with an attainable pass and a mountain with an unattainable pass have the same records, including the pass height, all exterior silhouettes and all dry areas? This means the same two tops, the same law and the same views as above. The records may be designed for the pair.

## How long is the detour?

Before solving. "Even if I know the exact height of the best pass, the acres above each height and all the skylines, how far might I have to walk to stay within a small allowance of the pass? Does limiting how quickly the gradient can change force a useful bound?"

A new question-only reader separated total descent from the lowest point. A shortcut dips to the pass, climbs 30 metres, dips to the pass a second time, and climbs to the summit. A long way has one dip to the pass. With ten metres' allowance on the lowest point either is allowed, so take the shortcut. With ten metres' extra total descent the shortcut is disallowed. Each route's lowest point is at the pass.

Here the allowance is strictly positive and applies to the lowest point. A person can roam freely on the entire square. Count distance on the map in kilometres, allowing every ordered finite sampling. Ask how much distance can be compulsory, even on two smooth terrains with identical observations and a common gradient bound. Separate a worst case over observation records from a result for a record held fixed. If possible explore ground distance and total descent separately.

## Can I actually get across on foot?

26 December, after the work on the cost and the length of a route. “The two tops are at 800 m. I know the pass is exactly 400 m. I can walk wherever I please. If you tell me I can get across at 400 metres, does that mean I can actually get across on foot? And if I know the whole distribution of heights and the skylines seen from outside, can I tell?”

A fresh question-only AI reader offered a continuous ridge zigzagging to its endpoint, with successive unavoidable lengths 1/n and every shortcut too low. The continuous crossing succeeds and the finite walk fails. The next test is to see which differences we can realise on smooth hills, holding the records fixed. Ask separately about continuous crossing, finite length and attaining the infimum of total descent. This is a mathematical question about length. It ignores steepness limits, weather, exposure and every other issue of safety on a real walk.

## Can the two walks be the same walk?

26 December, after first obtaining the five combinations of three separate yes-or-no answers. We began considering the following problem while writing up those combinations, before attempting its proof. The motivating question about descent and the visible outline is quoted above.

“Both summits are 800 m. The best pass is exactly 400 m. A walker is free to roam the whole mountain. Suppose there’s a route of finite length that never goes below 400 m. There’s also a continuous route whose downhill steps add up to just 400 m, however far it might go. Can I count on finding a single route that manages both? Would knowing every waterline area and the views from all round settle it?”

Use the same smooth square, whole-mountain access and fixed records. The issue is one route, finite map length and total descent at most 400 m, over all partitions. The descent bound forces the floor bound on that route. Seek a universal implication or two smooth landscapes with opposite answers and the same surveys. A possible counterexample was suggested by the earlier turns of the ridge. The comparison with the reader is retrospective as regards that idea and the definition of a combined walk. No example of opposite answers to this new question has yet been verified at the time of writing.

A fresh AI reader saw the two questions only. Their rival counted just the height lost to the lowest point. Imagine that every finite dry crossing has a 10 m rise before the last descent to the pass and that an infinite winding route has no rise before the pass and no dip after it. The rival says yes. The intended question says no. The 10 m is for interpretation only. If a single positive rise were unavoidable on every route it would conflict with the approximation theorem. There need be no fixed lower bound on the wasted descent among finite walks at this exact floor.

## Can we spend just a little more descent on the same hill?

“Two tops are at 800 m, the pass at exactly 400 m. If there is some finite walk between them keeping dry at 400 m, can I always get as close as I like to paying just 400 m of total descent on a finite walk, with my feet still dry? Does this cost more and more distance?”

Hold the terrain and the floor fixed. Keep the same smooth square and allow continuous routes of finite map length, with descent counting all the dips. The intended approximation has a walk for each strictly positive tolerance. A stronger question asks whether a common length bound exists for those walks on this one terrain. Aim to prove approximation in general and characterise when a common bound exists. This is a follow-up to the two different routes on hill VI.

A fresh AI reader saw the question above. The alternative asks for a bound across all mountains with those heights. Imagine a series of winding dry ridges, each twice as long as the last, with a single descent and ascent along each and no shorter crossing. On each hill one route attains the exact cost for every tolerance. There is no common bound across those hills. This is a test of the quantifiers, not an existence claim for such a sequence in the smooth model.

## How much distance for the last saving?

“What price in walking distance do I pay for saving the last bit of extra descent? Keep dry at the 400 m pass. If I can allow an extra centimetre downhill, or a millimetre, how does my shortest walk change? If I alter the hillside just enough to make the exact 400 m possible, how long might that walk be?”

A fresh AI reader saw only this question. A 1 km walk between two 400 m points dips twice to 399.994 m, coming back up each time. A level walk takes 3 km. If allowed 1 cm more water depth the first walk is possible. If allowed 1 cm total descent it fails by 2 mm. At 1 mm both readings require 3 km. Here the waterline must always be respected. An equivalent dry test uses two 6 mm rises above the waterline with returns to it. Counting just the lowest point accepts the shortcut. Counting every descent rejects it at either allowance.

For the precise follow-up fix 98 ≤ u ≤ 99 on the six-answer family. The new variable e is spare total descent in metres. The shortest length is map distance in km for paths at height ≥ 400 m and within a bill of 400+e. The question is about order of growth as u approaches 98 and e goes to zero. There is no claim of a universal rate for all smooth landscapes or for physical hills. The research conjecture is that turns with index of order N³ cost a total length of order N, when the allowance is exponentially small in N⁶ and the fractional shortfall in sway is at most a constant times 1/N². This came from the formula for the bump. The rates have not yet been checked at the time of the question reading.

After the rate in fractional swing was found, the physical size of a change to the same hillside became important. For 98 ≤ u ≤ 99 use the largest vertical discrepancy at corresponding map points relative to setting 98. Seek a comparison valid with constants independent of u. This is a distance between whole maps. The difference in the recorded skylines, waterline areas or pass heights remains zero. No observational test of that unrecorded discrepancy is implied.

## How much will one height measurement settle?

“If an entire family of hills looks identical from outside, could just one height measurement on the inside settle which hill I’m on, and how long the walk has to be? And how does the answer depend on the accuracy of that one reading?”

An independent AI reader distinguished a known fixed spot from an unknown location. If the fork is at 600 m on one hill and 640 m on another and the walks take 3 and 5 km, a 600 m reading at the fork correct to ±10 m selects the first. Both hills may have a 600 m point elsewhere. At ±50 m even a measurement at the fork does not settle it. This comparison addresses the reading of the question only.

For the local comparison assume the terrain is known to belong to the subfamily 98 ≤ u ≤ 99. Choose the sampling position once and for all, before seeing the terrain, with exact coordinates and one exact elevation. Compare all pairs of members using the maximum height difference over the square. Test what can fail if we allow any positive uniform error. This is not a claim about every family of hills.

## What if I choose a great many spots?

“Suppose you know the two summits, the height of the pass between them, the views from all round, and the ground area above every possible waterline. I then let you take as many exact height readings as you want on the mountain, choosing your next spot as you go, so long as you eventually stop. Can you tell whether you can walk between the summits at pass height? Can you tell whether one walk stays dry, has finite length and avoids every extra downhill step?”

A fresh AI reader pointed out that a walk strictly at the height of the pass would already fail at the summits. A straight ridge between two tops at 100 m comes down to 60 m and back up. The intended walk qualifies at the 60 m waterline. The literal level walk cannot even start. We permit contact with the waterline, including its lowest point. The 50 m waterline mentioned in the reading also gives a dry walk but is not the critical level here.

The terrain class here is again all admissible smooth squares. We seek a single fixed reference hill and one common record of all exterior views and area surveys. Any finite list of chosen map points, even if selected after seeing the reference landscape, should have identical heights in examples realising every possible combination of the four answers. The examples may depend on the locations. If this holds, applying it to the spots actually visited by any deterministic rule that stops on the reference gives the same replies at every stage, by induction. This last observation would be a written argument. An entire exact cross-section or infinitely many accumulating readings are outside this point-query claim.

We strengthened this test after the reader's response. Ask also about arbitrary choices of whole cross-sections in a fixed direction, with all partial derivatives there. An instrument can act on its entire past record before choosing the next location. Only termination at the reference hill is assumed. For an even stricter test, can a single smooth movie of hills, known to the surveyor in advance, give all answers arbitrarily close to its starting frame?

A fresh AI question-only reader proposed the hill h(x,y) = 1 − (x²−1)² − y² with pass at zero. A straight walk on y = 0 between (−1,0) and (1,0) reaches zero at x = 0. It qualifies under the intended weak inequality. Every walk crosses x = 0 where the height is −y², so none can keep strictly above the level. This is a test of the wording alone. The polynomial does not satisfy the boundary requirement of the square. The conditions used in Lean compare the height to the floor with ≤ and include the touch.

For the movie the surveyor knows the entire family in advance, but is not told which frame they have. There is one unknown real parameter. Terrain height must be infinitely differentiable jointly in time and both map coordinates, even at the start. The intended test is whether every instrument which stops on the initial hill gives exactly the initial response on frames with each possible answer at arbitrarily small positive times. It may inspect entire fixed-direction sections with derivatives. This is a deterministic question with exact real data. A rule that waits forever on the starting frame is excluded.

## Is there just one hill where we have to give up?

“I know the entire smooth movie of the hill, but I don't know which frame I'm standing on. Suppose that the first frame is impossible to recognise from any finite number of exact height readings, even choosing each spot after all the earlier readings. Can a survey still settle the walking questions with finitely many readings on every hill that differs from the first? And once I've found a single height different from the opening hill, how many more readings could I need?”

A fresh question-only AI reader asked whether “finitely many” gives a common budget. Suppose one can detect change at frame 1/n on the nth reading, then always settle the four questions with two further readings. Suppose no procedure can guarantee a fixed maximum number for that first detection. Success on each changed hill then says yes, and the uniform reading says no. Both versions are worth testing. The first film and the identities of the six answers are already known. The technique proposed before the proof is to find the centre of the bump from four exact heights on each of five carefully selected cross-sections. The intended upper bound does not assert minimality. The survey sees only the ideal height at a known point of the square. It may compare real numbers for exact equality and perform arbitrary functions of its replies.

## What if I walk along the ridge to take the profile?

“In the same known smooth film of the two hills, I have a height profile taken along a survey track starting at the join, going towards the side with the winding ridge. Could that one profile tell me what no fixed finite number of cross-sections the other way could guarantee? How straight would the track have to be?”

The source is the survey problem above, restricted to that particular film. The track and positions on it are known. Heights are observed without occlusion or rounding at all points along the track. A continuous track starts at the join and enters the positive side arbitrarily soon. It may bend or double back. We seek to recover the dial and hence the four walking answers from an arbitrarily short initial part of the profile. The intended question concerns information from the whole profile, with infinitely many values, rather than a new finite point count.

A fresh AI reader given the question and source description alone suggested a rival reading. Must the profile identify the frame itself? If two hills have the same finite monotone descent and ascent, and differ only by a small bump below 400 m away from the track, the four walking answers are all yes, but the profile cannot tell the hills apart. This is a test of meaning. The intended result in the film is stronger than mere failure to recover the time. We will test whether two genuinely different hills can agree in a whole neighbourhood of the join, even while each differs from the opening hill. The setting may then agree although the terrain differs elsewhere.

## If I actually cross, what does the walk itself tell me?

“Suppose I actually manage a walk between the summits without going below 400 metres, on one of the hills in the known film. Will the height profile of my own walk tell me which of the walking answers applies? What if I can make only finitely many perfectly accurate stops, on a route that I know is dry?”

A fresh AI question reader suggested that I might ask whether my particular route achieved the saving. Suppose it descends steadily from 800 m to 400 m and climbs back to 800 m, except that I climb back from 500 to 600 once and descend that stretch again. My own finite, dry walk loses 500 m. The personal reading gives yes, yes, no, no. On the hill there is a route omitting that backtrack. The intended existence questions give four yeses.

We know the positions and heights all along a continuous crossing, with no straightness, finite length or monotonicity requirement. In comparing two possible frames the same track must have the same height at each visited place. We seek a proof that their dials, hence all four answers, coincide. For the opposite finite test we seek one common finite dry track, chosen in advance on the opening hill. On another hill every exact observation at finitely many stops made by an adaptive survey could agree and the very same track still be dry, yet no walk on the hill could spend just 400 m downhill. These are questions about the one film, with full access to terrain positions. No elevation profile is inferred from a photograph.

## Can I take the remaining readings on my walk?

“Now that I have spotted a change, how few more height readings could I get away with, if I only take them on the route I walked? Can two stops settle the walking questions?”

This refines the previous question about the same known film. A previous reading, possibly elsewhere, differs from the opening hill. We know where it was. We know all positions of a continuous dry crossing on the unknown hill. We seek a uniform upper bound on further exact point readings for identifying the dial, without a promise of walking in any fixed order. The location of the first difference bounds how narrow the changed strip can be. We can revisit points of the path in that strip. The second stop may depend on the first reply. No assumption of finite computation with exact reals is made.

A fresh reader given the question and source context alone proposed a test. Suppose four possible settings all agree on the first discrepancy, but on three separate stretches A, B and C of a route there are small bumps in the patterns 000, 010, 100 and 101. Read A first, then B after a zero, C after a one. This distinguishes all four. Each fixed pair misses a distinction. This tests the wording only. It is not an example in our film. The question asks for sufficiency, leaving optimality and comparison with two preselected stops open.

## How does this affect the earlier survey question?

The first bound of twenty recovers the full dial at a fixed list of points once the position of a change is known. The refinement on the dry walk suggests looking for a two-reading answer in the original problem even on a hill where no such walk exists. The first location can use the position of a discrepancy. The second can use the first reply too. Require all four walking answers, allowing different dials to be treated alike if they have the same answers. For example, at settings 99.6 and 99.8 all four answers are no. A reply compatible with precisely those two settings would succeed at the walking task and fail at the dial task. This is a refinement of the earlier survey and two-stop questions, with the same exact real observations.

## Is one more reading ever insufficient?

“Suppose I already know one spot where the height differs from the opening hill, and I know its exact new height. Could I always decide whether a dry crossing exists by taking just one more reading anywhere I like?”

The question concerns the same smooth film, at 400 metres including equality. The crossing may have infinite length. A fresh AI question reader suggested distinguishing “I can choose the best next spot” from “every spot works”. Suppose a spot rose from 420 to 430 metres on two hills. Measuring their common 500-metre summit will fail, but a reading at the only pass would separate 399 from 401. This tests the wording. Our film has no such pair of pass heights, as its best pass is fixed.

We therefore try the most favourable interpretation for the surveyor. Let the second position depend on both the position and exact height of the first discrepancy. Seek one possible observation shared by many frames, for which every further choice leaves some pair of frames with opposite answers. This is a worst case, conditional on a supplied observation. We do not impose a rule for how that observation arose. A first aim is to leave an entire vertical survey column unchanged in value, without requiring its normal derivatives to agree.

## Can the two places be marked in advance?

“Can I mark the rest of the survey on the map now, before another reading? Will two marked spots tell me if I can get across dry, or would it take a third to answer the other walking questions?”

A fresh AI reader suggested counting the supplied spot among the two, or letting one new reading guide the other. Imagine an initial height that tells you which of two passes matters, followed by a reading at the relevant pass. Two readings in sequence suffice. To mark both options before the first reply requires three in that test case.

Here the initial discrepancy is supplied separately. None of the additional readings has been made. We know the film and the position where the height changed. We use the entire interval of settings. Seek two new locations chosen together to decide just the existence of a continuous dry walk. Test whether a third new location fixed at the same stage suffices for all four questions. The earlier arbitrary-observation lower bound applies to either task. An upper bound of three by itself would leave open whether two preselected locations suffice for all four.

## Could the instrument be a little off?

“I know the shape of this family of mathematical hills and have found one exact spot height that differs from the opening hill. If my next heights are a little off, can two more readings still tell me whether I can get across between the summits at or above 400 metres? What if I know we are well away from the borderline?”

A fresh AI reader proposed an instrument with a common offset. Two possible pairs of heights are (410, 420) m and (410, 421) m. A common offset preserves the difference, so they can be told apart. With separate errors of at most 0.5 m, the report (410, 420.5) m fits both. These numbers test the interpretation.

Here each further height may have its own error, bounded in absolute value. The same exact first observation, including its location, can be known in both cases. The further spots can be marked together before either reply. The test for a gap is in the hidden setting, since the pass is always 400 m. Look for an explicit positive tolerance in metres after fixing the known location, the sampling positions and a positive gap from 99.5. Without the gap, test whether even a full map with arbitrarily small positive error might allow both answers.

## Can we identify every dial with six more fixed heights?

“Once I've noticed a difference, can I find out which setting I'm on with just six more readings marked on the map now? Even if I can't get across?”

This refines the question about twenty extra heights. We know the film and the location of an actual change. The goal is the dial, which need not give the time or the whole landscape. Mark at most six further sites together, before seeing any further heights. Allow all times showing a change, including settings with no dry path. Use exact point heights. There is no requirement to use the supplied changed value. We seek an upper bound.

A fresh AI reader suggested adaptive choices. Suppose eight settings share the initial change and all block the crossing. At seven possible sites, each reading says whether the setting exceeds the corresponding threshold from one to seven. Three sequential choices suffice by halving the list. Any six fixed sites leave two adjacent settings indistinguishable. The intended task would fail on that test. This is a test of the wording only.

The earlier sources are the full dial recovery question above and the distinctions between crossing and identification in the paper’s survey chapters. This refinement arose during the investigation.

## If the last mark can move, what is the sharp number?

“If I can choose where to put the last mark after seeing the first heights, are three enough to get the actual setting, and could two ever be too few, even knowing exactly how high the first change was?”

A fresh question-only AI reader distinguished recovering the setting from recovering the crossing answer. Two hills might share a first change at height five and every further observation at the three chosen marks. If they both block the crossing, but their dials read six and seven, the crossing answer would then be settled and the setting unresolved. These numbers are for interpretation only.

The question refines the previous six-spot test for this film. The supplied changed position and exact height are separate. We allow exact real data and arbitrary functions of the replies. For sufficiency mark the first two locations together, then let the two heights guide the choice of the third. For necessity seek a single supplied position and changed height such that, for every choice of first further position and every rule taking its reply to a second position, two compatible frames give matching replies and distinct dials. Test this on blocked frames, where classification of the walk itself is already trivial. The proposed upper bound may reuse the finite shortlist and phase selection proved for other tests. The difficulty in the proposed lower bound comes from the possibility of an uninformative reading on a whole interval of settings.

## Can we get down to five fixed marks?

This is a refinement of the six-spot question for the same family. A separate question-only AI reader considered six pairs of settings. Say one reply identifies the pair. Each pair differs only on its own patch, and the six patches are disjoint. A surveyor who sees that reply can choose the right patch and finish with one more reading. Five locations fixed before the reply may miss the right patch.

Here the location of a genuine discrepancy is known. The five locations may depend on that position, but must work for every frame showing a change there. Neither the sites nor the decoder can use the numerical height of the initial discrepancy. The five marks are chosen together. The aim is the exact setting even on blocked hills, using exact real heights. The earlier sharp count of three sequential readings is a different question.

## Does choosing as you go actually save a reading?

“I tell you where the height has changed on the hill, and I give you no other information about this reading. You can mark three more places on the map before measuring any of them. Will you always know the exact setting afterwards, even if you can’t walk across?”

A fresh question-only AI reader suggested choosing the same three marks for every report. Imagine four disjoint patches, one raised by one or two metres throughout its interior. Given its centre, one other interior mark settles the rise. Any trio fixed before hearing the location misses a whole patch. The two rises would then agree at the marks.

We keep the same film and the position-only input used in the five-spot upper bound. All three further sites can be chosen after learning the location of an actual discrepancy. They must be fixed before seeing their heights. The first height itself is not supplied. This last qualification matters. To refute the guarantee, the two competing frames must each show a change at the initial position. They need not give the same value there.

## Can both complete cuts decide whether a walk is finite?

“You pointed out one spot where the hill changed. Those two marks that tell me if there is a dry crossing — if I survey the whole hillside sideways through both those marks, will I know whether the walk is of finite length?”

A fresh AI reader saw only the question and source context. They distinguished existence from requiring all dry routes to be finite. Start at the summit with a finite dry route. Before taking it, do out-and-back detours of lengths c/j, each in half the remaining time reserved for detours. For small c these stay dry. They approach the summit continuously at the end but their lengths have divergent sum. Thus existence gives yes and universality gives no. Here the question is existence.

The initial information is only the position of a genuine change. We want one position where every sufficiently close choice in the specific family of pairs on page 57 could be misleading about finite dry length. The survey may know both entire profiles through those two marks. We allow the two frames to depend on the chosen pair. This is a test of that particular method. The minimum for all four questions using arbitrary fixed spots need not follow.
