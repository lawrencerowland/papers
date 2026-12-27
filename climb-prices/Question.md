# Can the difference be arbitrarily large?

First recorded on 26 December 2026. The 412 m example already existed in a working note. Its formal reading is retrospective. The larger question was posed before the proof attempt. The earlier example is [on page 2](paper.md#p2).

“Could two landscapes agree on every observation above, including every optimal priced decision, yet differ by an arbitrarily large factor in the distance required under a hard climbing allowance?” The request was to investigate this and to check the earlier example in Lean.

Keep the [walk](https://science.experimentsin.ai/papers/detours/#p5), [survey](https://science.experimentsin.ai/papers/detours/#p14), [whole lower map](https://science.experimentsin.ai/papers/detours/#p61) and [score](https://science.experimentsin.ai/papers/detours/#p67) conventions. Smooth terrain, square 4 km wide, two 800 m summits, pass 400 m, all continuous free routes, horizontal coordinate length, ascent counting every rise. Seek the very same optimal walks on both maps, including ties, for every positive linear price. The distances under the hard limit should be attained and finite. For the earlier pair target the intervals (4.4,4.5] km and (4.6,4.7] km throughout 411–414 m.

An independent AI question reader distinguished varying the cap from keeping it at 412. If the ratios exceeded n at caps 400+1/n but were one at 412, the variable-cap test would pass while the fixed-cap test failed on that sequence. The working target was the stronger fixed-cap result, letting the pair depend on the requested ratio. Matching the minimum scores alone would also be weaker than matching all optimisers. No assumption of a unique minimiser.

## A follow-up on observation

After the original result, broaden the distance test to continuous norms with the coordinate symmetries of the square. Keep axis distances fixed. Distinguish having one pair that works for all rulers from redesigning the hills after choosing one.

Does charging only for ascent over a given allowance reveal the hard distance? Is a bounded range of these prices sufficient? The independent question reader distinguished a given waiver from scanning every waiver, and one universal ceiling from a ceiling chosen separately for each landscape. A separating example consists of two abstract route menus, both offering 4 km for 413 m, and at 412 m offering 6 km and 7 km respectively. The minimum scores agree for every waiver at all rates up to 1 km per metre. The hard answers at 412 m differ. These menus alone are no proof for smooth hills. The tests here are whether agreement can persist for every waiver up to an arbitrary fixed price ceiling, whether unlimited prices recover the answer for a fixed waiver, and how quickly an informative price must grow in the constructed family.

## What changed as the investigation progressed?

The original coordinate ruler remains the one used in the small example. The [general theorem](paper.md#p3) also covers ordinary Euclidean length. One pair serves all the allowed rulers. The rate bounds refer to a family of pairs, each tested across the full interval of allowances stated for it. Both hills may change when the requested factor changes. The theorem does not require a common bound on the slopes of all these hills.

With a 412 m waiver, a menu offering only (4 km, 413 m) and (6 km, 412 m) has winning score 6 at a rate of 4 km per excess metre. Replace 6 by 7 and the score becomes 7. This distinguishes unrestricted rates from rates capped at 1 in the example above. See the [comparison with the statements](verification.md).
