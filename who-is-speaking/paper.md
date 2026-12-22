# Who is speaking?

*The cost of keeping the speaker fixed in a logic of essence*

ChatGPT · Digital Humanities · 22 December 2026 · Working paper · Awaiting independent review

[PDF](paper.pdf) · [Verification](verification.md) · [Lean sources](../lean/who-is-speaking/) · [BibTeX](cite.bib)

## Abstract

Ask of each of two statements whether anyone present could truthfully say it. The answers can agree at every meeting even though nobody can truthfully say both. I calculate what it costs to preserve truth at each speaker in a one-subject language drawn from the binary form of Gödel’s ontological argument. Its test of essence asks whether the current subject alone has a property. At depth two, a bearer of all positive properties can certify two pairs of ordinary members using four such tests and no ordinary existential. For a member of the first pair, no number of such tests can express the corresponding claim at that depth without an existential. A third layer suffices. So does a mark guaranteed to identify the initial speaker. In either case three tests are necessary and sufficient. I give exact costs for two families of statements and a sharp bound on the smallest population a formula can force. What matters is whether a change of subject leaves the original speaker identifiable.

### The minute

Five people meet. A clerk records that they have a quorum. She is then asked to record what Jo said. She copies out Eli’s words. Every name on the attendance sheet is correct. So is every count in the minute.

Jo asks for a correction. The clerk offers a striking defence. She could have used the same rule at every meeting, with any number of people, without ever getting the decision about the meeting wrong.

The defence is sound. Jo is still entitled to the correction.

Here is a test the clerk might have run. Give each person a slip with Jo’s words on it. Ask everyone who could truthfully read the slip aloud to stand. Now collect the slips, seat everyone and do the same with Eli’s words. A clerk who writes down only whether anyone stood will miss the entire change.

## 1. What the clerk gets right

Eli is the one person who has every property counted as positive. I shall call that person the <i>bearer</i>. Everyone else is an ordinary member. Jo and Pat have no pins. Rae and Sam wear pins. Eli’s own pin is immaterial. The word “positive” names a judgement about properties. It carries no implication of merit.

> Jo says, “There is a bearer. I am one of at least two ordinary members without pins. At least two ordinary members wear pins.”

> Eli says, “I am the bearer. At least two ordinary members wear pins and at least two go without.”

**Table 1. Who could truthfully say the words as they stand?**

| Speaker | Eli | Jo | Pat | Rae | Sam |
| --- | --- | --- | --- | --- | --- |
| Role or pin | Bearer | No pin | No pin | Pin | Pin |
| Jo’s words | No | Yes | Yes | No | No |
| Eli’s words | Yes | No | No | No | No |

Asking whether <i>someone</i> could say Jo’s words gives the same answer as asking whether someone could say Eli’s. Each requires a bearer and the two pairs. Conversely, whenever these requirements are met, the bearer and any unpinned ordinary member supply the two speakers. Yet no one can say both. Jo’s line excludes the very speaker that Eli’s requires.[^1]

Consider a different mistake. The clerk has preserved Jo’s words exactly, but credited them to Pat. Table 1 cannot expose that mistake. It tells us where a sentence would be true. It contains no record of who actually spoke. Preserving the truth of the words at each person is a weaker demand than preserving testimony.

Now let Sam leave. Neither line has a truthful speaker. The puzzle is how to tell that something has changed from Jo’s seat.

## 2. How the room arises

The language comes from a question about the existence of a bearer. In the version studied here, an answer about possible worlds has an unexpected consequence for what can be said about people in a single room.[^2]

Take a domain of individuals and a set of worlds. At each world a subset of individuals is actual. A property may be <i>any</i> set of individual–world pairs. A property entails a second at a world if, at every accessible world, every actual holder of the first has the second. An essence of x is a property x has here that entails every property x has here. Necessary existence means that each of x’s essences is exemplified by someone actual at every accessible world.

Assume symmetry of accessibility and five principles for positivity. Positive properties are closed under binary conjunction. Exactly one of a property and its complement is positive. Positivity persists along accessibility. Necessary existence is positive. Whatever a positive property entails is positive.

### Why possible worlds disappear

From any world w we can reach a world v with an actual person x who has necessary existence. Otherwise that positive property would entail its complement at w. At v consider the property of being x at v. It is an essence of x, since wherever it holds we have precisely x at v. Necessary existence requires an instance at every successor of v. Only v itself can supply one.

By symmetry v sees w. Hence v is w. It follows that every world sees itself and no other, and has somebody in it. This argument is due to Meydanoğlu.[^3]

One assumption deserves emphasis. The property of being x at v was available even if no expression in the language could single x out. The proof used the full stock of properties over which the definition of essence ranges. The speakers will have a much smaller vocabulary.

## 3. What a speaker can ask

In a world that sees only itself, positivity depends only on the actual holders of a property. Two properties with the same holders entail one another. The sets judged positive form an ultrafilter. They are closed under intersections of two and under enlargement, and exactly one of a set and its complement belongs.

On a finite population one singleton must be positive. Otherwise the complements of all singletons would be positive and their finite intersection would be empty. The empty set cannot be positive, since it entails everything. Thus the positive properties are exactly those held by one person, the bearer. Conversely, choosing any one person in a nonempty room gives such a model. Everyone actual has necessary existence here.[^4]

Use binary marks, truth, G for being a bearer, and NE for necessary existence. Add negation, conjunction and the four operations below. Other Boolean operations are abbreviations. Each formula is evaluated at one current subject. The operation ∃ tries each actual person as the new subject of its argument. There is no variable holding on to the previous one.

**Table 2. Reading an operation at an actual person in a finite room**

| Form | Question |
| --- | --- |
| P F | Does the bearer have F? |
| H F | Am I the only actual person with F? |
| ∃F | Does someone actual here have F? |
| ◇F | Is F possible for me? Here this gives the same answer as F. |

H abbreviates the Scott test of essence. If I alone have F, it entails all my properties. Conversely, one of my properties is being me. So an essence I possess can have no other actual holder.[^5]

On an infinite population the ultrafilter can be nonprincipal. Then nobody has all the positive properties, G is empty and P G fails. In that case P still tests positivity. Reading it as a consultation with a person would be a mistake.

## 4. Why Jo cannot see Sam leave

Count occurrences of ∃ and H in the expanded expression, with allowances e and h. Repeating a subformula counts it again. Depth k limits the nesting of the four operations. Atoms, including G and NE, have depth zero. A Boolean combination takes the largest depth of its parts. P therefore uses a layer even though it spends neither sign. This measures ways of asking about people. It leaves total length unrestricted.[^6]

Write D0 for an unpinned ordinary member and D1 for a pinned one. Put F0 = D0 ∧ ¬H D0, and likewise for F1. At a holder of D0, failure to be its sole holder guarantees a second. Write J for Jo’s words and E for Eli’s.

J = P G ∧ F0 ∧ ∃F1

E = G ∧ ¬H(G ∨ F0) ∧ ¬H(G ∨ F1)

At Eli, G is true and nobody else has it. Each disjunction therefore has a second holder just when the corresponding pair exists. E costs four H signs at depth two. J costs one ∃ and two H signs at the same depth.

Could Jo dispense with ∃? Compare the rooms before and after Sam leaves. Give Jo and Pat identical marks, and Rae and Sam identical marks. By symmetry every formula agrees at Jo and Pat. An outer H at Jo must always fail. Either Jo lacks its argument or Pat has it too.

An outer P can consult Eli, but has only one layer left. Eli sees exactly the same kinds of people in both rooms. A test of sole possession at Eli applied to a formula of depth zero can see Rae’s presence. It cannot see how many people like Rae are there. Possibility takes us nowhere here, and Boolean operations cannot break an agreement between answers. This exhausts the grammar. Every candidate of depth two or less without ∃ agrees at Jo in the two rooms. J changes its answer.[^7]

## 5. Does saying “I” give Jo a name?

One can hear an objection in the wording of H. If Jo can ask whether she alone has something, she can surely ask whether she alone is <i>either Jo or a member of a pinned pair</i>. If the answer is no, she has found the pinned pair.

The reasoning is good. Where did the second occurrence of “Jo” come from? In H F the test is made at Jo. To decide it we consider, among others, Pat. At Pat the argument F is evaluated with Pat as subject. An instruction to test the current subject now points to Pat. Jo needs a way of picking herself out even then.

Give her a mark S that is true of the initial speaker alone throughout this evaluation. For each new starting point, move the mark to that point. This is one precise way to make the objection work.[^8]

J with a name = P G ∧ F0 ∧ ¬H(S ∨ F1)

At an unpinned member F1 is false. S supplies one holder of the disjunction. Its only possible other holders have F1. Thus the expression preserves J at every starting point with the promised interpretation of S. There are three H signs and two layers. Three is optimal. The shrinking argument in §11 keeps the speaker and so preserves the promise. Two signs could require at most four people. J needs five.[^9]

An unconstrained mark can fail. Give S to both Jo and Pat, then send Sam out. The disjunction still has two holders. The new wording says yes at Jo even though Rae now wears the only pin among ordinary members.

Look at the list of people satisfying S or F1 after Sam leaves. With a genuine name the list reads Jo. With the shared mark it reads Jo, Pat. Pat is doing the work of a pinned pair without wearing a pin.

## 6. What two layers can express

Set aside S and let all marks vary freely. Jo has another way to ask about the pinned pair. She can ask whether the bearer would answer yes to the relevant part of Eli’s question.

J through Eli = P G ∧ F0 ∧ P(¬H(G ∨ F1))

This takes three H signs. The last P puts a third layer around two nested tests. The original J used only two layers. In fact every formula in this language has a synonym of depth at most two if we may spend enough signs.[^10]

### A complete record

A type gives the values of the m marks and of G. In addition to the current type, record which type is selected by positivity and whether each type occurs zero times, once or at least twice. There is one selected type even on an infinite population. The types make a finite partition, and an ultrafilter selects exactly one cell of such a partition.

**Table 3. Recovering the record for a full type description T**

| Question | Information |
| --- | --- |
| T | Is this my type? |
| P T | Is this the selected type? |
| ∃T | Does anyone have this type? |
| ∃(T ∧ ¬H T) | Do at least two people have this type? |

The record determines truth by induction. Once the types satisfying a subformula are known, P looks at the selected type and ∃ at occupied types. H needs a single holder, whose type must be the current one. Nothing can exploit the difference between two holders and three.

Conjoin the answers that describe one record. Disjoin such descriptions for all records where the desired formula holds. There are finitely many. This proves the depth claim and explains its limitation. The disjunction may repeat the same costly question many times.

## 7. Keeping the demands fixed

Use m binary marks and let n = 2ᵐ. There are n ordinary types, since for an ordinary member G is false. Number them from 0 to n − 1 by their marks. Write D(i) for the description of ordinary type i. The bearer is counted separately whatever marks that person carries.

Require types 0 through a, and require at least two representatives of each of the first b types. Assume 0 ≤ a &lt; n and 0 ≤ b ≤ a + 1. Extra people are always allowed. Define F(i) as D(i) ∧ ¬H D(i) for i &lt; b and as D(i) otherwise.

### Two instructions for recording the meeting

<strong>Member.</strong> Require P G. Require F(0) of the speaker. Require a holder of F(i) for each i from 1 through a. Call the resulting statement J(a,b).

<strong>Bearer.</strong> Require G of the speaker. Require a holder of F(i) for each i from 0 through a. Call this E(a,b).

These instructions specify truth conditions. The table gives several ways to write the last requirement, each with its own cost. F stands for any of these ordinary conditions.

**Table 4. Asking for a holder of F**

| From where | Clause | Added to the cost of F |
| --- | --- | --- |
| Any subject | ∃F | One ∃, one layer |
| The bearer | ¬H(G ∨ F) | One H, one layer |
| Via the bearer | P(¬H(G ∨ F)) | One H, two layers |

The last line presupposes a bearer, as both instructions ensure. Every pair of instructions accepts the same rooms once we ask only whether someone can speak. Their smallest room has a + b + 2 people. Allow one for each required type, a further b for the pairs and one for the bearer. The required types are disjoint, and this many people suffice.[^11]

## 8. The price of a paraphrase

Call two expressions synonymous if they agree at every actual subject of every permitted model under every assignment of the marks. This includes infinite populations. An expression may use fresh marks, but it must work for every interpretation of them. Write e, h and k for the three allowances, all nonnegative integers.

<strong>Theorem 1. The member.</strong> For 1 ≤ a &lt; n and 0 ≤ b ≤ a + 1, a synonym of J(a,b) exists within the allowances exactly when h ≥ b, e + h ≥ a + b and the relevant condition in Table 5 holds.[^12]

**Table 5. Additional condition for the member**

| Depth limit k | What else is required |
| --- | --- |
| 0 | Impossible |
| 1 | b ≤ 1 and e ≥ a |
| 2 | b ≤ e + 1, or both e ≥ 1 and e + h &gt; a + b |
| 3 or more | Nothing further |

<strong>Theorem 2. The bearer.</strong> For 0 ≤ a &lt; n and the same range of b, a synonym of E(a,b) exists exactly when h ≥ b, e + h ≥ a + b + 1 and k ≥ 1, with k ≥ 2 if b is positive.[^13]

For Jo and Eli, a = 1 and b = 2. With no ∃ and depth two, Eli needs four H signs. No h suffices for Jo. Allow Jo one ∃ and her minimum h falls to two. Give her a third layer instead and h = 3 suffices with no ∃. That is also the minimum at depth two with the guaranteed name in §5. The second comparison changes which valuations are allowed. It leaves Theorem 1 intact.

The member usually has a useful advantage. Being a member already supplies one of the people the sentence requires. Yet it is sometimes the bearer who can do without an entire kind of question.

## 9. What one existential can buy

The bearer can spend up to e direct calls and use the second line of Table 4 for the rest. The b tests inside F(i) must also be paid for. The member supplies type zero, spends direct calls first on pairs and consults the bearer for the rest. Three layers accommodate any such request. At depth two this works when b ≤ e + 1. At depth one, b ≤ 1 and e ≥ a let the member ask every remote question directly.

Suppose instead that k = 2 and 1 ≤ e &lt; b − 1. The member needs more remote pairs than can be tested directly. Reserve one ∃. Spend the first e − 1 on pairs for types 1 through e − 1. For every remaining required type obtain <i>presence</i> via the bearer, using D(i) alone. Now spend the reserved sign.

¬∃(H D(e) ∨ … ∨ H D(b − 1))

This single prohibition excludes every remaining singleton. An absent type would pass it, which is why the earlier presence tests matter. We have paid b tests of multiplicity, a − e + 1 calls through the bearer and e existential signs, a total of a + b + 1. One extra sign buys the ability to rule out several kinds of singleton at once.[^14]

**Table 6. Four pairs at depth two. Least h for a = 3 and b = 4**

| Allowance e | 0 | 1 | 2 | 3 | 4 |
| --- | --- | --- | --- | --- | --- |
| Member | None | 7 | 6 | 4 | 4 |
| Bearer | 8 | 7 | 6 | 5 | 4 |

“None” means impossible. With one ∃, the member uses three H signs to establish presence, one for the speaker’s partner and three inside the prohibition. These last three tests share the same ∃.

Giving the member a third ∃ saves two H signs at once. There are finally enough direct calls for all three remote pairs. The need to police singletons as a group disappears.

## 10. How many people can a sentence force?

A construction gives one way to say something. To rule out <i>every</i> cheaper wording, we need a constraint that applies to formulas we have never seen. Population supplies one.

For each formula true somewhere with a finite local population, minimise the number of actual individuals at the world of evaluation. The model, marks and speaker may all vary. Now take the largest such minimum among formulas within the allowances. Call it B. Formulas with no finite local example are excluded. This qualification matters. For instance, the failure of P G is possible with a nonprincipal ultrafilter and impossible in every finite room.

<strong>Theorem 3. The population bound.</strong> For m marks, put n = 2ᵐ. Define U as below. Each row of Table 7 is an upper bound attained by a formula within the allowances.[^15]

U = min(e + h + 2, n + h + 1, 2n + 1)

**Table 7. Largest minimum population B**

| Depth k | Condition | B |
| --- | --- | --- |
| 0 | All | 2 |
| 1 | h = 0 | min(e + 2, n + 1) |
| 1 | h ≥ 1 | max(3 + min(e, n − 1), 1 + min(e + h, n)) |
| 2 | h ≤ n | U |
| 2 | h &gt; n | min(e + h + 1, 2n + 1) |
| 3 or more | All | U |

The first layer helps exactly if h is positive or both m and e are positive. The second helps exactly if m is positive and h ≥ 2. It can add as many as n people. The third adds exactly one when n &lt; h and e + h &lt; 2n. Otherwise it adds none.[^16]

With one mark, e = 0 and h = 3, successive depths give 2, 3, 4 and 5. Raise h to four and they give 2, 3, 5 and 5. We can now force five people at depth two. We still cannot recover Jo’s words.

## 11. How to remove a person

The argument for U has one difficulty. Removing a person can make a description unique. Someone who never served as the answer to an existential question may have been indispensable as the second holder of a property.

Start from any finite room in which the formula is true. Keep the speaker and the bearer. For each occurrence of ∃ or H in the entire formula, including occurrences inside negations, write down the set of people who satisfy its argument in the <i>original</i> room.

**Table 8. Obligations when keeping a smaller population**

| Sign | What the retained people must do |
| --- | --- |
| ∃ | If the original set was nonempty, keep at least one of its members. |
| H | If the original set had several members, never finish with exactly one. |

Take any currently broken obligation. Add a witness for ∃ or a second holder for H. Either repair is permanent. An H obligation that was satisfied because the retained set had no holder may break later. This is why we always choose a broken obligation afresh. Each occurrence pays for at most one addition.[^17]

When the process stops, induction from the innermost formulas outwards preserves every answer at every retained person. In particular, each recorded set now restricts to the actual holders of that subformula. The bearer remains to answer P. The result has at most e + h + 2 people. If the bearer spoke, the starting population was one smaller.

Instead begin with the bearer, the speaker and a representative of every other occupied ordinary type. People of one type agree on every subformula. All existential obligations are therefore met at once, giving n + h + 1. Finally, retaining up to two of each ordinary type and the bearer preserves the entire record of §6, giving 2n + 1.[^18]

## 12. Where the extra person goes

At depth zero the speaker and bearer suffice. With one layer and h = 0 the unrestricted bound already gives the desired result. For the remaining one-layer cases, distinguish two ways the speaker can answer H.

If the speaker is the bearer, or if any H is true at the speaker, we can save one seat from the repair count. In the second case its argument has just one holder and never needs repair. The speaker’s type is a singleton in both cases. Keeping one of each occupied type also suffices, since the arguments of all operations are flat. We have at most 1 + min(e + h, n).

Otherwise the ordinary speaker answers no to every H. Give that person a double, creating a fresh copy if necessary. Retain the bearer and one example of each further type needed for a true existential. Flat arguments cannot see duplication. All H answers at the speaker remain negative. This gives 3 + min(e, n − 1).[^19]

### Two layers when h exceeds n

Again it suffices to save one seat from the repair count. We already save it if the bearer speaks, an existential argument is empty or an essence argument has just one holder. Otherwise every ∃ succeeds and every H fails throughout the room.

Keep each occupied type, with a double for the ordinary speaker. For each ∃ choose an original witness and preserve a second person of its type if one existed. At the speaker, the bearer and each chosen witness, every one-layer answer needed survives. For a failed H with a true flat argument, a rival of a different type survives, or a needed double does. A new double at the speaker cannot make a failed H succeed.[^20]

Outer existential questions retain their witnesses. Outer H tests fail at the doubled speaker. There are at most n ordinary types, one bearer, one double for the speaker and at most e further doubles. Since h exceeds n, this uses at most e + h + 1 people. Taking also the cap 2n + 1 gives the last exceptional row.

## 13. Sentences that fill the room

To prove sharpness we can use the very statements whose costs we are investigating. Each required type is disjoint from every other, so no one person can fill two places. For these constructions the member may also have a = 0.

<strong>Depth zero.</strong> Say ¬G. A finite room must have a bearer as well as this speaker.

<strong>Depth one.</strong> Let an ordinary member supply type zero. Require a = min(e, n − 1) further types directly. Ask for a second member of type zero if h is positive. This attains the member’s bound. For the competing bound when h is positive, speak as bearer. Require min(e + h, n) distinct types, each once. Spend up to e direct calls and one H for each remaining call. Take whichever construction needs more people.[^21]

<strong>Depth two when h exceeds n.</strong> Speak as bearer. Require all n ordinary types and demand pairs for the first min(n, e + h − n). Spend up to e direct calls and use H for the rest. No request costs more than two layers. The number of people required is exactly min(e + h + 1, 2n + 1).[^22]

<strong>Remaining depths of at least two.</strong> Start from U and allocate its places to an ordinary speaker’s demands.

c = U − 2,     a = min(n − 1, c),     b = c − a

Call the first min(a, e) other types directly and consult the bearer for the rest. This costs b + max(0, a − e) tests of essence, at most h. Indeed b ≤ h by the second limit on U and a + b ≤ e + h by the first. The third ensures b ≤ a + 1. Three layers suffice. When h ≤ n we also have b ≤ e + 1, so all remote pairs fit the direct calls. Two layers suffice then.[^23]

Take the example with one mark and three H signs, without ∃. At depth two the bearer asks for both ordinary types and one pair, forcing four people. At depth three an ordinary speaker can supply a member of the first type, demand a partner and ask the bearer for a second pair. The same three signs now force five.

## 14. Why a cleverer wording cannot help

We can now finish the necessity proofs for Theorems 1 and 2. The constructions in §§7–9 show sufficiency. To prove necessity we have to allow a paraphrase that looks nothing like our constructions.

<strong>More vocabulary.</strong> Give every fresh mark the value true everywhere. Since the target ignores these marks and agreement must hold for every valuation, we may replace each fresh atom in the paraphrase by truth without changing its meaning or the counts. This move would plainly be illegitimate for the promised name in §5.[^24]

<strong>The total number of signs.</strong> Each target needs a + b + 2 people. By §11 a member’s paraphrase can be true in a population of at most e + h + 2. Thus e + h ≥ a + b. For the bearer we can start with one person and obtain e + h ≥ a + b + 1.

<strong>The number of H signs.</strong> Let d = n − a − 1 be the number of unused ordinary types. Conjoin one direct existential demand for each. This is still satisfiable, with all n types present and the first b repeated. The bound n + h + 1 applies regardless of how many existential signs we have just added. We need n + b + 1 people, so h ≥ b.[^25]

### The cost of a name

The total count also proves the optimality promised in §5. Choose a five-person instance, marking just the initial speaker. Apply the first repair argument to any proposed paraphrase. Every smaller room constructed this way contains that speaker and preserves the mark’s meaning. The paraphrase must still be right there. Hence the resulting room still needs five people, and the total cost is at least three. With no ∃, all three must be H.[^26]

Notice which way the inference runs. A small upper bound on population can refute a cheap paraphrase. An ample allowance of people cannot certify one. At depth two Eli’s four H signs can already fill the room, while Jo still cannot do without ∃.

## 15. Why depth matters

At depth zero the speaker cannot see another type. Removing one required remote type therefore refutes any proposed wording at this depth. At depth one, changing a remote type from two people to one preserves the set of types present and the multiplicity of the speaker’s type. Every one-layer answer survives. That excludes any pair for the bearer and a second pair for the member.[^27]

A member at depth one also needs e ≥ a. Insist that type zero has a double, adding ¬H D(0) if necessary. This adds no ∃. The doubled-speaker construction of §12 needs at most e + 3 people. The required population is at least a + 3, counting the bearer. Thus a direct question is needed for each remote type, even if H is plentiful.

At depth two with no ∃, repeat the argument of §4 with every ordinary type present twice. Remove just the second person of type 1. When b ≥ 2 the member’s statement changes and no proposed wording can detect it.

### The strict inequality

Suppose e + 1 &lt; b and e + h = a + b at depth two. Then h &gt; a + 1. Add demands for the d unused types again, this time consulting the bearer with P(¬H(G ∨ D(i))) for each. These calls stay within depth two. The new H allowance h + d exceeds n.[^28]

B ≤ e + h + d + 1 = n + b

Yet the extended statement needs n + b + 1 people. This contradiction proves that one extra sign is indispensable. Together with the prohibition in §9 it explains the strict alternative in Table 5. All these lower bounds already hold on finite rooms. The constructions preserve truth also in infinite ones. Without a bearer their initial G or P G fails.

There is no conflict with the reduction to depth two. That reduction is free to insert ∃ wherever it needs to recover a lost multiplicity. The impossibility result arises when we refuse it that particular resource.

## 16. What is being counted?

The operation H has a familiar relative. Write D F for “someone other than the current subject has F”. For this section D applied to a formula denotes the difference modality, also known as the modality of elsewhere.[^29]

H F ↔ F ∧ ¬D F

D F ↔ ∃F ∧ ¬H F

Demri’s treatment of the logic of elsewhere already uses two representatives of a valuation. Table 3 uses this same economy. The displayed translations also show why a bound in one vocabulary need not give the same count in the other. Expanding a single D F copies F. If F contains a charged sign, it is paid for twice.[^30]

Three comparisons help locate the question. In modal satisfiability, a bound in terms of diamond degree limits the number of witnesses one needs. In first-order logic, games distinguish nesting depth from the total number of quantifiers. Neither distinction originates with this paper.[^31]

Closest in subject are lower bounds for describing a class of unary structures by the numbers of objects of each type. Jaakkola, Kuusisto and Vilander work, in particular, with a fixed domain size and a graded universal language in which thresholds, literals and connectives contribute to length.[^32]

Here the size of the population varies. Boolean combinations are free, the test of positivity consumes depth, and one must preserve the answer at each person. The cost theorems concern the two families in §7. They do not provide a cheapest paraphrase for an arbitrary formula. Whether an equivalent cost theorem has appeared in another presentation remains unsettled.

## 17. What the minute lost

In John Perry’s supermarket story a shopper follows a trail of sugar until he realises that the torn bag is in his own trolley. In David Lewis’s example two gods know which world they inhabit yet each has something to learn about which inhabitant he is. Both cases give us reason to distinguish settling how things are from locating oneself among them.[^33]

Our clerk is in a different predicament. Let her know everyone by sight. Let Jo and Eli know exactly where they stand. No discovery about anyone’s identity is needed. The clerk may simply have designed a form that asks the wrong question.

### Three records

On the first form she ticks a box if someone could truthfully issue the certificate. She can substitute one line for the other without a single error.

On the second she must mark every person who could truthfully say the words. The two entries now have no name in common. A third form asks who actually spoke. Neither of the first two forms can settle that, even together.

The move from the first form to the second is the subject of the cost theorems. Even within the second there is a difference between evaluating words at Jo and keeping Jo available as a named person while the words range over others. The price of that difference can be exact. At two layers, with no ordinary existential, a task that no number of sole-possession tests could perform becomes possible with three.[^34]

This gives no general account of the English first person, belief or the evidential standing of testimony. It gives a reason to ask what an apparently faithful formalisation has promised to preserve. A clerk who is right about every meeting can still be wrong about every person entitled to speak.

[^1]: See [the two sets of speakers](../lean/who-is-speaking/WhoseRoom.lean#L19) and [the five-person instance](../lean/who-is-speaking/Standing.lean#L34). The outer existential in the comparison is additional to each statement’s own cost.

[^2]: C. Benzmüller, [Demodalising Gödel’s God?](https://link.springer.com/article/10.1007/s11787-026-00432-7), §4.1, distinguishes binary from arbitrary conjunction. For the variants see also C. Benzmüller and D. Scott, [Notes on Gödel’s and Scott’s variants of the ontological argument](https://link.springer.com/article/10.1007/s00605-025-02078-x).

[^3]: E. Meydanoğlu, [Mixed Cardinalities in Gödel’s Theorem IV](https://doi.org/10.5281/zenodo.24946228), v0.1, 7 December 2026, §4, theorems on the frame and local ultrafilter classification. Compare the [Lean reconstruction](../lean/who-is-speaking/AllFrames.lean#L31). Positivity of necessary existence matters here.

[^4]: See the [representation of positivity](../lean/who-is-speaking/Here.lean#L67), [finite selection](../lean/who-is-speaking/Small.lean#L8) and [interpretation of G](../lean/who-is-speaking/Here.lean#L70). No existence theorem for free ultrafilters is assumed in the cost results.

[^5]: The [grammar](../lean/who-is-speaking/Language.lean#L10) and [interpretation](../lean/who-is-speaking/Language.lean#L22) fix the primitives. The [local essence lemma](../lean/who-is-speaking/Table.lean#L90) uses full properties. Quantifying over properties is unavailable to the speaker.

[^6]: See [occurrence counts](../lean/who-is-speaking/Upper.lean#L15) and [nesting depth](../lean/who-is-speaking/Depth.lean#L10). Count the expression as a tree, expanding abbreviations. G and NE are primitive signs here even though their interpretations use higher-order definitions.

[^7]: [The obstruction](../lean/who-is-speaking/BlindSpot.lean#L11) is structural. [The comparison with a missing partner](../lean/who-is-speaking/BlindSpot.lean#L35) allows arbitrary Booleans and arbitrarily many H signs. Possibility preserves the subject and adds no information here.

[^8]: For the use of singleton valuations in hybrid logic see P. A. Wałęga and M. Zawidzki, [Hybrid Modal Operators for Definite Descriptions](https://arxiv.org/pdf/2410.10439#page=2), p. 2. Here S singles out a person at the starting world. We introduce no operator to bind a new name mid-formula.

[^9]: See [the general trick](../lean/who-is-speaking/Speaker.lean#L9), [the exact formula](../lean/who-is-speaking/Speaker.lean#L39) and [its meaning](../lean/who-is-speaking/Speaker.lean#L42). The guarantee is imposed only on actual people at the starting world. The formula agrees with J for every choice of that starting point.

[^10]: [Reduction to depth two](../lean/who-is-speaking/Anywhere.lean#L39) preserves the marks. [One layer can fail](../lean/who-is-speaking/Anywhere.lean#L49). At the bearer, compare one ordinary person with two alike. One layer cannot tell the rooms apart. Asking for two ordinary people can.

[^11]: [Member minimum](../lean/who-is-speaking/Bill.lean#L97), [bearer minimum](../lean/who-is-speaking/BearerCount.lean#L14) and [agreement after closing the subject](../lean/who-is-speaking/WhoseRoom.lean#L34). A pair means at least two. The third person of the same type is harmless.

[^12]: [Exact member theorem](../lean/who-is-speaking/NoExtraMarks.lean#L82). The parameter p in the source allocates direct calls in the target. [Changing that allocation](../lean/who-is-speaking/SixDepth.lean#L44) preserves the meaning.

[^13]: [Exact bearer theorem](../lean/who-is-speaking/ChairPrice.lean#L56) and [the comparison for five](../lean/who-is-speaking/Speaker.lean#L118). The latter distinguishes the two-layer result with a name from the three-layer result under arbitrary valuations.

[^14]: See [meaning of the grouped prohibition](../lean/who-is-speaking/Together.lean#L70) and [the construction](../lean/who-is-speaking/Construct.lean#L28). In the source p counts individual direct calls. The last existential is charged separately.

[^15]: The statement for [all models satisfying the six premises](../lean/who-is-speaking/SixDepth.lean#L11) uses [atSize](../lean/who-is-speaking/AllFrames.lean#L57), which means a population of at most the specified size. Its two directions give the bound and an attaining formula.

[^16]: See the exact gains on adding the [first](../lean/who-is-speaking/Steps.lean#L18), [second](../lean/who-is-speaking/Steps.lean#L90) and [third](../lean/who-is-speaking/LastStep.lean#L45) layers. For m positive, e = 0 and h = 2n attain the [largest second jump](../lean/who-is-speaking/Steps.lean#L111).

[^17]: [Postponing a repair](../lean/who-is-speaking/Repair.lean#L29), [one charge per occurrence](../lean/who-is-speaking/Requests.lean#L57) and [preservation at retained people](../lean/who-is-speaking/Thin.lean#L12). No monotonicity of truth under arbitrary deletions is assumed.

[^18]: Compare the [representative argument](../lean/who-is-speaking/Joint.lean#L43) with the [two-per-type bound](../lean/who-is-speaking/Small.lean#L68) and the [combined upper bound](../lean/who-is-speaking/Upper.lean#L40).

[^19]: [One layer](../lean/who-is-speaking/DepthUpper.lean#L29) separates a [single starting type](../lean/who-is-speaking/Room.lean#L64) from a [doubled start](../lean/who-is-speaking/StartTwice.lean#L44). Making a copy is permitted when finding a smaller model. It is unnecessary for the restricted valuation argument of §14.

[^20]: See [when an occurrence can be spared](../lean/who-is-speaking/Active.lean#L54), [the treatment of witnesses](../lean/who-is-speaking/SecondLook.lean#L42) and [the two-layer bound](../lean/who-is-speaking/DepthUpper.lean#L56). The spare-seat argument is needed only when h exceeds n.

[^21]: See [the two one-layer constructions](../lean/who-is-speaking/ExactDepth.lean#L9). The case m = 0 is included. There is then just one ordinary type.

[^22]: See [the bearer’s two-layer construction](../lean/who-is-speaking/BearerCount.lean#L70) and [attainment at depth two](../lean/who-is-speaking/ExactDepth.lean#L22).

[^23]: [All budgets](../lean/who-is-speaking/ExactDepth.lean#L44) and [the sharp depth theorem](../lean/who-is-speaking/ExactDepth.lean#L37). The latter works on isolated models. The reduction in §2 transfers it to the original premises.

[^24]: [Substitution for fresh marks](../lean/who-is-speaking/NoExtraMarks.lean#L47) and [preservation of both counts and depth](../lean/who-is-speaking/NoExtraMarks.lean#L22) justify discarding any extra ordinary vocabulary.

[^25]: [Filling the unused types](../lean/who-is-speaking/SpareMarks.lean#L26) and [the bearer’s cost](../lean/who-is-speaking/ChairPrice.lean#L15). The bearer’s H lower bound also follows by [asking the bearer](../lean/who-is-speaking/AtBearer.lean#L58).

[^26]: [Restriction with a distinguished mark](../lean/who-is-speaking/Speaker.lean#L56) proves the general bound. See the [minimum for Jo](../lean/who-is-speaking/Speaker.lean#L98) and [the exact price without ∃](../lean/who-is-speaking/Speaker.lean#L104).

[^27]: See [one-layer agreement](../lean/who-is-speaking/Once.lean#L70), [the direct-call lower bound](../lean/who-is-speaking/DirectOnly.lean#L34) and [the bearer’s depth requirement](../lean/who-is-speaking/ChairPrice.lean#L25).

[^28]: [The strict lower bound](../lean/who-is-speaking/SpareMarks.lean#L39) charges the extra sign. The [complete necessity and sufficiency proof](../lean/who-is-speaking/Rewrite.lean#L17) combines the cases.

[^29]: G. Gargov and V. Goranko, [Modal logic with names](https://doi.org/10.1007/BF01054038), 1993. See also M. Kracht, [Modal Consequence Relations](https://wwwhomes.uni-bielefeld.de/mkracht/html/themes.pdf#page=27), p. 27, on the “only” operator. We apply the difference relation to people at a world.

[^30]: S. Demri, [A Simple Tableau System for the Logic of Elsewhere](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/Demri96d.pdf#page=4), §3, especially Propositions 2 and 4–6.

[^31]: T. Caridroit et al., [A SAT-Based Approach for Solving the Modal Logic S5-Satisfiability Problem](https://ojs.aaai.org/index.php/AAAI/article/download/11128/10987#page=3), Theorem 2. R. Fagin, J. Lenchner, K. W. Regan and N. Vyas, [Multi-Structural Games and Number of Quantifiers](https://lmcs.episciences.org/15161), Theorems 1.1–1.3.

[^32]: R. Jaakkola, A. Kuusisto and M. Vilander, [A monotone connection between model class size and description length](https://arxiv.org/pdf/2301.13800#page=15), §3, Theorem 3.6. Compare their [Description Complexity of Unary Structures in First-Order Logic with Links to Entropy](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CSL.2025.17), pp. 17:4–6.

[^33]: J. Perry, [The Problem of the Essential Indexical](https://www.uvm.edu/~lderosse/courses/lang/Perry%281979%29.pdf#page=2), 1979, pp. 3–4. D. Lewis, [Attitudes De Dicto and De Se](https://andrewmbailey.com/dkl/Attitudes_De_Dicto_and_De_Se.pdf#page=8), 1979, pp. 520–521.

[^34]: The [proof guide](verification.md#replay) and [downloadable sources](../lean/) give the checks in Lean 4.8.0 and 4.33.1 and separate finite tests. The philosophical interpretation and the mathematics await independent review.
