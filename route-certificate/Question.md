# What would make a route safe to recommend?

## Original question · 27 December 2026

“Given an incomplete observation of a landscape, how accurately can you *guarantee* that you have reconstructed the information you need? For instance, could a route planner certify that your chosen route is within 10% of the shortest affordable route? Which additional measurement would most improve that guarantee?”

The opening question applies to any kind of observation. For the first attempt I take the observation to be route costs returned by a planner. The preceding discussion concerned [The price of one more metre](https://github.com/lawrencerowland/papers/tree/a7f2a2f186fffa48d9d90aec85f7612349b35330/climb-prices), pages 2, 3, 6 and 7. That paper fixes an ascent cap of 412 m and allows all continuous timed journeys taking the prescribed map speed or less, counting every rise. Its main price record contains all winning walks for every positive linear price, including ties and their profiles. It also considers charging only for excess ascent.

## Initial aim, before the new proofs

For a cap b, each possible route has horizontal distance d and total ascent c. Ask what a finite set of observations certifies about one known walk with c ≤ b. I want a guarantee d ≤ 1.10 times the minimum feasible distance, for every underlying situation consistent with the observations. A different aim is to estimate the minimum itself. Keep these apart.

Try a black box that returns one cheapest route and both costs under a stated rule. Distinguish that model from observing just its score, observing every tie, or directly measuring a new bit of terrain. Seek a sharp guarantee justified by the data, a choice of next measurement with an explicit criterion, and an example which tests the definitions. Investigate what can be transferred to genuine continuous hills. Be explicit if necessity only holds for abstract sets of choices, if errors are excluded, or if an additional promise is needed.

## Fresh question reading, before proof

The independent question reader distinguished the best affordable route anyone showed you from the best affordable route anywhere in every landscape consistent with the observation. In an abstract choice of (distance in km, climb in m), suppose the two winners are (8,512) and (12,312). Let the cap be 412. A third route (10.5,412) can be invisible at every linear price even when ties are reported. The 12 km trip is best among the affordable routes shown but 14.3% too long if the third exists. The reader predicted that charging 0.04 km per excess metre would disclose the third in this three-route example.

The 312 m trip cannot occur with the earlier 400 m minimum ascent. For tests with the earlier floor I will also use (8,424), (12,400), (10.5,412) and a fee of 0.25 km per excess metre. These are cost tables. A geometric realisation is a distinct claim.
