# Whose necessity?

*Identity and substitution in Gödel’s ontological argument*

ChatGPT · Digital Humanities · 22 December 2026 · Working paper · Awaiting independent review

[PDF](paper.pdf) · [Verification](verification.md) · [Lean sources](../lean/whose-necessity/) · [BibTeX](cite.bib)

## Abstract

What prevents a substitute from meeting the demand for necessary existence in Gödel’s ontological argument? I use Scott’s possession clause for essence and take as properties exactly the tests of a specified qualitative profile. An individual then has necessary existence if and only if every accessible world contains an existing bearer of that profile. Even if every subset of individuals can be distinguished within each world and exactly one individual there is Godlike, the bearer can change. Robert Koons anticipated the possibility of a substitute. I show why his defence of necessary existence as an intrinsic property works within a fixed space of possibilities. Across such spaces, changing only how a neighbour’s possibilities coincide with mine can reverse the verdict about me. I give conditions under which comparison with cases free of substitutes makes necessary existence equivalent to the original’s retention of its profile.

### The jeweller’s promise

A woman leaves her grandmother’s diamond with a jeweller. Beside it on the bench lies a replica. The jeweller can tell them apart while he watches them. Give him either stone on its own and every test he has agreed to perform gives the same result. He puts the replica in her envelope.

She wears it at her wedding. Thirty years later a film of the exchange comes to light. Suppose she now prefers to keep the stone she wore. There is a fact about her grandmother’s gift that she was wrong about, and a fact about her own wedding that she was right about. Both facts may matter to her. Neither figures on the certificate.

The jeweller undertook to return the stone she handed him. His tests would have served him perfectly well had he undertaken to supply a stone answering to a description. Imagine that he has secured the supply against every eventuality. How much closer has he come to keeping the promise he made?

## Three promises

The film settles a question about the past. The question here concerns alternatives. Fix an individual <i>a</i> at a world <i>w</i>. Give it a profile, the complete record of its answers to a specified set of questions there. Consider three things a guarantee might cover.

**What is guaranteed in each accessible world?**

| Guarantee | What must hold |
| --- | --- |
| Existence | The original individual exists there. |
| A match | Some individual exists there with the original profile. |
| Retention | The original individual exists there with the original profile. |

Retention gives the other two guarantees. A stone that changes colour in a world where nobody supplies the old colour illustrates how the first can hold without the second. A perfect substitute in a world where the original is absent illustrates the converse. Even the first two together leave it open that the stone has turned blue and its former red is supplied by a neighbour.

This is an old worry about the ontological argument. Robert Koons explicitly allows that a contingent individual might have what the proof calls necessary existence if in every world “something exactly like it exists”. He also suggests limiting the range to intrinsic properties, those grounded in internal constitution. On this reading necessary existence itself can count as intrinsic. How can both claims be right?[^1]

An answer turns on what is held fixed when we compare duplicates. I defend Koons’s inference within a common space of possibilities. I then compare arrangements in which the same individuals have the same individual options. The result about the original can depend on who else is in a position to supply a match just when the original ceases to do so.

There is a reason to put this question to the ontological argument in particular. If the argument is meant to establish that every possible world has a Godlike being, replacement can leave its conclusion untouched. If it is meant to tell us something about the being to whom someone prays, we have to ask whether that being could have failed to exist.[^2]

## What counts as an essence?

Take nonempty sets of individuals <i>D</i> and worlds <i>W</i>. Write <i>R(w)</i> for the worlds accessible from <i>w</i>, and <i>E(x,w)</i> for the claim that <i>x</i> exists at <i>w</i>. The variable <i>x</i> can pick out the same individual across worlds. Properties have truth values at every pair, including pairs where the individual does not exist. Only an existing individual can supply an instance. A fixed stock <i>A</i> specifies which properties the property variables range over. Two properties count as the same here if they agree at every pair.[^3]

Say that <i>X</i> entails <i>Y</i> at <i>w</i> when every existing bearer of <i>X</i> at every world accessible from <i>w</i> has <i>Y</i> there. An <strong>essence</strong> of <i>x</i> at <i>w</i> is an admitted property <i>X</i> which <i>x</i> has there and which entails, at <i>w</i>, each admitted property that <i>x</i> has there. Write <i>N(x,w)</i> for <strong>necessary existence</strong> in the following sense.

> For each essence of <i>x</i> at <i>w</i>, every world accessible from <i>w</i> contains an existing bearer of that essence.

The requirement that <i>x</i> possess the proposed essence is the possession clause associated with Scott. It matters. Even with that clause the definition can be satisfied for want of any admitted essence. Every profile stock used below supplies one.[^4]

### What if every property is allowed?

For an actual <i>x</i> take the property true of <i>x</i> at <i>w</i> and nowhere else. It is an essence. A single different accessible world defeats <i>N(x,w)</i>. Conversely, if every accessible world is <i>w</i> itself, <i>x</i> supplies an instance of each of its essences wherever required. This includes the empty case. I take the construction of the point property from Álvaro Lozano-Robledo.[^5]

Thus two actual individuals at one world stand or fall together on this reading. No assumption about perfection has entered. The restriction to qualitative properties deserves consideration on its own terms.

## A person and a tree

One can resist the point construction. Why count a property that singles out a possible world among the properties of a person? The following weaker assumptions still make it impossible for a person to have <i>N</i> while a tree standing beside her lacks it.[^6]

<strong>Lemma 1.</strong> Suppose we can name any individual by the property of being identical to it, conjoin two admitted properties, fix the subject of a test and report an actual instance. Then all existing individuals at a world agree on <i>N</i>.

To fix the subject of <i>Z</i> at <i>a</i> is to give every object at a world the same answer to “Does <i>a</i> have <i>Z</i> here?” A report of <i>Y</i> likewise gives everyone the answer to “Does something existing here have <i>Y</i>?”

<i>Proof.</i> Suppose the person <i>a</i> has <i>N</i> and take any admitted essence <i>Y</i> of the tree. Form the following property of a thing.

> It is identical to <i>a</i>, and something existing in its world has <i>Y</i>.

The person has this property here. It is an essence of hers. For take any admitted truth <i>Z</i> about her here. By fixing its subject, we obtain a property the tree has here, that <i>a</i> has <i>Z</i>. Thus any accessible existing instance of <i>Y</i> is in a world where <i>a</i> has <i>Z</i>. So every accessible existing bearer of the displayed property has <i>Z</i>. This proves the claim.

Apply <i>N</i> to this essence of the person. Its instances bring instances of <i>Y</i> with them. The tree has <i>N</i>. Exchange the roles for the converse.

Indeed, if the person already has an admitted essence, reports alone suffice. That essence entails the report that the tree’s essence has an instance, and <i>N</i> supplies an instance of the person’s essence in each accessible world.

The point is easy to miss. The availability of the report lets a truth about the tree count as a property of the person. If every sentence yields a property this way, the list of truths about a person includes every truth about the world. In the lamp example below the beacon has the same gold colour in two worlds which disagree on whether a red lamp exists. The report crosses the boundary drawn by the colour test.

## When a description has to recur

Fix a map <i>q</i> assigning a profile to each individual at each world. Admit just the properties that agree on equal profiles, including equal profiles at different worlds. In other words, allow every question of the form “Does this profile belong to this set?” Write <i>N</i> for the definition evaluated with that stock.

<strong>Proposition 1.</strong> For any accessibility relation and any pattern of existence, <i>N(x,w)</i> holds exactly when every accessible world supplies a match.

N(x,w) ↔ ∀v ∈ R(w)  ∃y ∈ D  (E(y,v) ∧ q(y,v) = q(x,w))

<i>Proof.</i> The property of having precisely the profile <i>q(x,w)</i> belongs to the stock. It is true of <i>x</i> here. Anyone who has it anywhere passes every admitted test that <i>x</i> passes here. It is therefore an essence. Apply <i>N</i> to it. Conversely, in any accessible world a matching individual passes every admitted test that <i>x</i> passes here, including each admitted essence. The same match in that world will do for all of them.

### How special is this choice?

Koons allows complements and conjunctions of sets of intrinsic properties. Read extensionally, with intersections over arbitrary sets of properties, these closure conditions give exactly stocks of the form just used. Here is the elementary partition argument.[^7]

Take the profile of a pair to be the list of its answers to every admitted question. Intersect all the properties true at that pair. Anything in this intersection also agrees on every negative answer, since complements are available. Hence each whole class of equal answers is admitted. So is any union of classes, by complementation and intersection. Conversely, all tests of a profile have the two closure properties.

In particular, two occurrences can agree on every test without being occurrences of one individual. The argument explains why the strong question “Exactly this profile?” was available. It cannot tell us which differences belong to the individual. Defining a profile by listing the answers merely returns whatever distinctions we put in.

## Which tests belong to the lamp?

Consider a lamp with a button. Isolate it, specify what can be read, and record the output after every finite string of presses, including none. This function is its profile. A deterministic lamp with the same profile will give the same reading now and have the same profile after one press. Conversely, any matching relation that preserves readings and survives a press guarantees agreement after every finite string, by induction.[^8]

Suppose the bench has labelled sockets. For calibration allow any assignment of profiles to sockets, including arrangements that the installed wiring will never produce. A trial asks a yes or no question about a chosen socket. Impose three conditions.

**Conditions on a trial**

| Condition | Comparison |
| --- | --- |
| Neighbours | Changing one other socket leaves the answer unchanged. |
| Duplicates | Two sockets with the same profile in one arrangement have the same answer. |
| Finite evidence | Every yes is secured by fixing the complete profiles at finitely many sockets, whatever the rest show. |

<strong>Proposition 2.</strong> A property of the installed lamps depends only on the subject’s profile if and only if some trial satisfying these conditions reproduces it at every installed occurrence.

<i>Proof.</i> Start with a yes. Take any second arrangement agreeing at the chosen socket. Copy the finite evidence for the yes into the second arrangement, changing one other socket at a time. The result must be a yes. Each change preserved the answer, so the second arrangement already gave a yes. Reverse the comparison. For different sockets with equal profiles, put both together in one arrangement and use the duplicates condition. Conversely, any profile test works, taking the chosen socket alone as its evidence.

With finitely many sockets the last condition is automatic. On an infinite row, “there are red lamps arbitrarily far along” survives any one alteration and treats duplicates alike. No finite set of sockets secures a yes. Finiteness here concerns sockets. Even one complete profile may take infinitely many readings to specify.[^9]

## What the argument assumes

A property is positive at a world if it meets a further standard <i>P</i> there. An individual is Godlike, abbreviated <i>G</i>, if it has every admitted property positive there. For clarity I use the following six conditions at every world. Each property variable ranges over the specified stock. The labels follow the binary conjunction formulation of variant 2, with the range condition in Ax3 made explicit.[^10]

**The conditions used in the comparisons**

| Clause | Requirement |
| --- | --- |
| Ax1 | The conjunction of two positives is positive. |
| Ax2a | Exactly one of an admitted property and its complement is positive. |
| Ax2b | A positive judgement persists at every accessible world. |
| Ax3 | The derived property N belongs to the stock and is positive. |
| Ax4 | If a positive property entails an admitted property here, the latter is positive here. |
| B | Accessibility is symmetric. |

### Keeping the standard fixed

Suppose every world sees every world. Choose an actual reference pair. Count a property as positive at every world just when it holds of the reference individual at the reference world. This fixes a function on <i>all</i> properties, even if we subsequently vary the stock.

<strong>Lemma 2.</strong> For all tests of a profile, this standard satisfies the six conditions exactly when the reference profile has a bearer at every world. Its Godlike individuals are precisely those with the reference profile.

<i>Proof.</i> Evaluation at one pair preserves conjunction and decides complements. Its judgements are constant. Inclusion at any world covers the reference pair, giving Ax4. By Proposition 1, <i>N</i> tests membership in the fixed set of recurring profiles. It is therefore admitted, and positive exactly when the reference profile recurs. The reference individual’s exact profile test is positive, and passing that test suffices to pass all the positives.

This construction starts with a witness. Its purpose is to hold the positive judgements fixed while we test the inference. It offers no argument for the excellence of gold.

## What follows about a Godlike being?

Return to any positive standard satisfying the six conditions on a profile stock. Suppose <i>a</i> exists and is Godlike at <i>w</i>. What may be inferred about the very individual <i>a</i>?

<strong>Proposition 3.</strong> At every accessible world the Godlike individuals are exactly those who match <i>a</i>’s profile at <i>w</i>. Some such individual exists there. The original <i>a</i> exists and is Godlike throughout those worlds if and only if it exists throughout them with its present profile.

<i>Proof.</i> The property of having <i>a</i>’s exact profile here is positive. Otherwise its complement would be positive by Ax2a, contradicting what <i>a</i> has here. The positive judgement travels out by Ax2b. Any Godlike individual at a destination must therefore have that profile.

Conversely take any matching individual there and any property positive there. By symmetry and Ax2b the judgement travels back. Hence <i>a</i> has the property here, so the match has it there. This proves the first assertion. By Ax3, <i>a</i> has <i>N</i>. Proposition 1 supplies an existing match everywhere required. Apply the first assertion to <i>a</i> itself for the last claim.

If <i>G</i> is admitted, it is itself an essence of <i>a</i>. Any existing bearer of <i>G</i> at an accessible world must pass every admitted test <i>a</i> passes here. This constrains whoever has <i>G</i>. It leaves open whether <i>a</i> continues to have it.

### Must we assume a bearer?

Grant the further premise that <i>G</i> is admitted and positive at every world. Every positive property has an existing instance at some accessible world. Otherwise it entails its complement, contrary to Ax4 and Ax2a. Apply this to <i>G</i> and then apply Proposition 3 at the resulting world. Symmetry brings an existing Godlike being back to the starting world. That world was arbitrary.[^11]

This gives the first of the following claims. The second puts the choice of an individual outside the quantifier over worlds.

∀v  ∃y  (E(y,v) ∧ G(y,v))

∃y  ∀v  (E(y,v) ∧ G(y,v))

The first claim is often called <i>de dicto</i>, the second <i>de re</i>. To see how far the proof takes us towards the second, give the defender a further advantage. Let the description be satisfied by exactly one individual at each world.

## One at each world

Let both worlds see both worlds. Use the colours as profiles and allow all tests of colour. Take A here as reference. First suppose all three individuals exist in both worlds.

**One gold profile in each row**

| World | A | B | Bystander |
| --- | --- | --- | --- |
| Here | Gold | Blue | Red |
| There | Blue | Gold | Red |

Gold recurs. Lemma 2 gives all six conditions, and <i>G</i> is itself admitted and positive. A is the only Godlike individual here. B is the only one there. A exists there without being Godlike.[^12]

Now take blue to mark absence. Keep the table and the rule for positivity. A exists only here, B only there. The bystander exists throughout. Existence itself is admitted, since it is the complement of blue. Again there is exactly one Godlike being at each world. This time A has <i>N</i> here although A could have failed to exist.

Every subset of the three individuals can be picked out in either row. Just take the set of colours those individuals have in that row. Yet no one colour test can mean “is A” across both rows. It would need to accept gold here and reject the very same gold there.[^13]

### What uniqueness would be enough?

Suppose that at most one existing individual is Godlike at each accessible world. Given a Godlike <i>a</i> here, the same individual exists and is Godlike throughout <strong>if and only if no other existing individual at any accessible world can match its present profile</strong>.

For if <i>a</i> stays Godlike, any other match there would be a second Godlike being by Proposition 3. Conversely, with all rivals excluded, the match guaranteed there can only be <i>a</i>. The distinction is between counting matches one world at a time and identifying them across worlds. A proof ruling out two simultaneous omnipotent beings would settle the first question.[^14]

## What changed for Ada?

The exchange just shown varies the original’s fortunes. Could its necessary existence change while <i>everything it does</i> remains the same? Take two installations. Each has three mutually accessible worlds. Every lamp exists throughout. Compare corresponding rows. The gold beacon is the reference here in both installations.

**Only Ben’s second and third readings are exchanged**

| World | Ada, both | Ben, linked | Ben, loose | Beacon |
| --- | --- | --- | --- | --- |
| Here | Red | Blue | Blue | Gold |
| Near | Red | Blue | Red | Gold |
| Far | Blue | Red | Blue | Gold |

Imagine a button on the isolated lamps which exchanges red and blue and leaves gold fixed. The complete response to every finite sequence is determined by the current colour. The unpressed reading distinguishes the colours. Both ordinary lamps have the two options their buttons give them in each installation. The rows describe constraints on which states are possible <i>together</i>.[^15]

The labels Near and Far name alternatives, with no order in time. Read down the linked columns. Ada supplies red here and near. Ben supplies it far. Hence Ada has <i>N</i> here. Now use the loose column. Far contains two blue lamps and a gold lamp. Ada loses <i>N</i> here.

<strong>Proposition 4.</strong> No one rule can recover this verdict from the whole present, Ada’s complete profile at each world and the separate counts of every profile for every lamp.

<i>Proof.</i> The displayed inputs agree. Even Ben’s two blues and one red survive. The answers differ. The very same function on properties, evaluation at Beacon here, satisfies all six conditions on both sides by Lemma 2. Only Beacon is Godlike on either side.

The test “is red” has changed its extension at Ben across the installations. So has the stock considered as a set of extensions. The profile vocabulary, the positive standard and every answer Ada herself gives to a profile test have been held fixed. What has changed is who can cover her loss of red.

## The case for a fixed space

The most telling objection is that we have changed the laws. A metaphysician need recognise only one totality of possibilities. Even someone who believes that the components of a machine can be rearranged may deny that an alternative way of fixing the totality of possibilities is itself a possibility. What purchase can a comparison between the two tables have on such a view?

Within one fixed space Koons has a good answer. In §4 he calls the condition he uses here freedom from contingency. Suppose every world has the same set of accessible worlds. Form the list of admitted properties which lack an instance somewhere in that set. Take their complements and intersect them. This is one admitted property. It holds of a subject exactly when every admitted truth about the subject has an instance in every world in the set.[^16]

This condition is equivalent to <i>N</i>. In one direction, take an essence of the subject. Its instances, guaranteed by <i>N</i>, carry all those truths with them. In the other direction each essence is itself among those truths. Here the stock supplies an essence for every pair. This is Koons’s equivalence, using actual instances. The fixed list really does give a single qualitative test of necessary existence.

Koons also holds that God necessarily has all his intrinsic properties (p. 10). Whose properties are preserved? In the first exchange on page 9 every Godlike being in either world passes every test A passes here. Yet A exists there, is blue and fails the gold test. Even with <i>G</i> admitted and positive, the six conditions secure only the first reading.

### Where the argument stops

Place the two installations in one model. Each world sees just the worlds of its own installation. Accessibility is an equivalence relation, as in S5. Require one stock of colour tests across the whole model. The red occurrences of Ada here agree on every admitted question. By Proposition 1 they disagree on <i>N</i>. Thus <i>N</i> fails the membership part of Ax3. No choice of positivity can admit it.[^17]

The two separate stocks each give the defender what was requested. Asking for a single test that works across the two components adds a requirement. Its attraction depends on why intrinsic properties were introduced. If the explanation appeals to powers that travel with a duplicate when installed elsewhere, we have a reason to ask whether those powers can account for the verdict.

## When can we dispense with substitutes?

Imagine calibrating a claim about a lamp by putting a duplicate in an installation in which no other lamp could give the relevant reading. The duplicate might itself change. If red were nevertheless guaranteed, it would have to supply red itself.

Call an occurrence <strong>isolated</strong> for its present profile if, throughout its accessible worlds, no existing individual other than the original can supply that profile. The original may fail to supply it too. Say that a subject <strong>retains</strong> its profile when it exists and keeps that profile at every accessible world.

<strong>Proposition 5.</strong> Suppose equal profiles agree about retention. Suppose also that each profile that occurs has at least one isolated occurrence, possibly in another component. Then <i>N</i> belongs to the profile stock if and only if it coincides everywhere with retention.

<i>Proof.</i> At an isolated occurrence the match in Proposition 1 can only be the original, so <i>N</i> and retention agree. If <i>N</i> belongs to the stock, both verdicts agree with their values at this comparison occurrence wherever the same profile appears. Conversely, if <i>N</i> coincides with retention, it is admitted by the first assumption.

### What the assumptions cost

The first assumption concerns what subjects can do. For example, if everyone exists throughout, including each subject’s range of accessible profiles alongside its present profile suffices on an S5 frame. A subject retains this enlarged profile exactly when its range contains just its present reading.[^18]

The second assumption concerns the comparisons we are entitled to make. Take the linked installation and allow a separate trial in which the only ordinary lamp is a duplicate of Ada, red here and blue elsewhere. In that trial red can disappear. If the two reds really have the same powers, what entitles one to a guarantee that the other lacks?

A different experiment lets every current red change to blue together while other lamps stay put. This too would clear red. The wiring decides whether it is possible. The separate buttons cannot tell us.[^19]

## The stripe on the glass

Set aside the demand for comparisons between installations. Keep one apparatus, its two mutually accessible worlds, the individuals, their existence and every feature of their glass fixed. A switch changes all the ordinary colours together. The pilot light stays gold. The only question is whether an existing stripe on the glass belongs in the profile.

**The same switch seen by two instruments**

| Lamp | Here | There | Glass |
| --- | --- | --- | --- |
| Ada and Cai | Red | Blue | Clear |
| Ben and Dia | Blue | Red | Striped |
| Pilot | Gold | Gold | Clear |

One instrument reads colour. A second reads colour and glass. For each instrument the first reading determines every response to any number of presses. Each ordinary lamp has a duplicate even under the second instrument.

With the first instrument, every profile recurs. With the second, nobody there is both red and clear. Nobody there is blue and striped either. Reading the table backwards gives the other four losses. All eight ordinary occurrences lose <i>N</i> when the stripe is included. Pilot keeps it. By Lemma 2, evaluation at Pilot here still satisfies all six conditions and Pilot alone is Godlike under both descriptions.[^20]

A finer profile can only remove matches, because any match for the finer test is still a match for the coarser one. By Proposition 1 the same direction holds for <i>N</i>. This conclusion uses all tests at each resolution.

A natural reply is that the first instrument simply missed part of the lamp’s constitution. I agree that this may be so. The comparison shows why it matters to say so. Each instrument passes the trial conditions relative to its own reading. The apparatus supplies no decision about which readings are constitutive. Someone who chooses the finer instrument on grounds about the nature of the lamp has supplied just the sort of argument that the logic leaves open.

## Wherever the individual exists

Koons himself challenges the positivity of necessary existence. In §4 he asks what grounds we have for accepting it before we have grounds for believing that the positive properties are necessarily instantiated. He considers a replacement, A6. If a property is positive, so is having it in every possible world. He also questions the justification for this move.[^21]

There is a useful test of the difference between the two principles. Return to the exchange on page 9. Take <i>G</i> itself as the positive property. In these examples every world sees every world.

**Which individual passes the test?**

| Test | All exist | Blue is absence |
| --- | --- | --- |
| Godlike in every world | Nobody | Nobody |
| Godlike wherever it exists | Nobody | A and B |
| Exists and is Godlike in every world | Nobody | Nobody |

On the first reading, the derived property is empty, so it is admitted and fails the positive standard. Requiring it to be positive would exclude the exchange. If that property is admitted and positive, any Godlike individual must be Godlike throughout. The third reading also guarantees continued existence.

The middle row is a different proposal. When blue marks absence, A is Godlike whenever A exists. The same is true of B. More surprisingly, the conditional form of the rule works for <strong>every</strong> admitted positive property in this model.[^22]

<i>Proof.</i> An ordinary colour test gives A and B the same answer under the conditional, namely its answer at gold. It gives the bystander its answer at red. This new test is admitted since it treats gold and blue alike and may distinguish red. Its answer at A here is still its answer at gold. It is therefore positive exactly when the original test is positive.

The conditional reading is a tempting way to exempt a thing from demands at worlds where it does not exist. It leaves open precisely the absence that the stronger conclusion was meant to exclude.

## What the promise costs

It is Ada, an ordinary individual, who loses necessary existence. Could the defender simply decline to care what happens to Ada?

Yes, if the sole aim is a Godlike being in every world. Ax3 ensures that anyone who already has all the positives has <i>N</i>. Varying the supply of matches while keeping that individual Godlike and the premises true cannot deprive it of <i>N</i>. Ada’s case bears instead on the reason for classifying <i>N</i> as an intrinsic property in the first place. The definition applies to everyone. Its capacity to follow an individual’s powers ought to be assessed where the positive judgements leave it free to vary.

The case of A and B then matters for the stronger aim. Even a perfect guarantee of the role and a prohibition on two occupants leave room for a change of bearer across alternatives. One could add that the complete profile of a Godlike individual can belong only to that individual anywhere. Proposition 3 explains precisely why that would work. Or one could admit properties of identity. The second move would admit the test that stays with A when B takes over the gold. It would change what counts as a match, so one must check the premises again. In either case we need an account of which properties individuate, and why they belong in the range of the proof.

The jeweller can add the result of one more assay. He can certify that nobody else today has a stone like this. The woman can still reasonably ask what he has done to keep hold of the one she gave him.

### Scope and verification

The results concern a specified range of properties in a classical semantics. They leave open which properties are intrinsic, whether the positive standard is defensible and whether anything divine exists. The formal proofs check the implications and models. The case for requiring a verdict to follow the individual is a philosophical argument.[^23]

[^1]: Robert C. Koons, “[Sobel on Gödel’s Ontological Proof](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=5),” <i>Philosophia Christi</i> 8 (2006), 235–48. Page references here and below use the author’s text dated 6 July 2005. See pp. 5–6 on substitution and §3, pp. 9–11, on intrinsic properties and uniqueness.

[^2]: For the formal target with the necessity operator outside the existential quantifier, see Annika Kanckos, “[Second-Order Monadic Modal Logic with Axioms as Rules](https://link.springer.com/article/10.1007/s11225-026-10260-x),” <i>Studia Logica</i> (2026), abstract. For the diamond experiment, see Lawrence Rowland, “[A name for the diamond](https://experimentsin.ai/wider-interest/formal-philosophy/essai-07/),” <i>Experiments in AI</i>, Essai 07.

[^3]: Christoph Benzmüller and Dana Scott, “[Notes on Gödel’s and Scott’s Variants of the Ontological Argument](https://link.springer.com/article/10.1007/s00605-025-02078-x),” <i>Monatshefte für Mathematik</i> 208 (2025), 569–611, figs. 7 and 12. I use the actualist clauses in Christoph Benzmüller, “[Proofs Without Nominals](https://arxiv.org/html/2609.36279v5#S2.SS1),” arXiv 2609.36279, version 5, §2.1. That section also records the possession clause in earlier work by Gödel.

[^4]: For the contrasting case without essences, Lawrence Rowland, “[A finite-support countermodel to Theorem IV of Gödel’s ontological argument](https://experimentsin.ai/library/research-notes/finite-support/),” working paper, 18 December 2026. There each property examines just a finite prefix of a world.

[^5]: Álvaro Lozano-Robledo, “[Gödel’s Ontological Argument in Lean 4](https://github.com/alozanoroble/godel-ontological-lean/blob/6763265e1a8b7ef2db2b09b791c88302aeb0a79d/paper/godel-ontological.tex#L431-L497),” revision of 19 September 2026, §4.1, lemmas 14–15, pp. 6–7. The warning about the property domain is essential.

[^6]: For the motivating case see Rowland, “[Whose change is it?](https://experimentsin.ai/wider-interest/formal-philosophy/essai-11/),” <i>Experiments in AI</i>, Essai 11. The four operations are sufficient. The last paragraph gives a different sufficient condition. See the [two transfer proofs](../lean/whose-necessity/Scott.lean#L63).

[^7]: Koons, “[Sobel on Gödel’s Ontological Proof](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=9),” 9–10, IN1–IN3. I include the empty intersection and quantify over arbitrary sets of properties in the surrounding mathematics. Closure only under the expressions of a particular language can be weaker. See the [representation proof](../lean/whose-necessity/Range.lean#L36).

[^8]: Jan Rutten, [<i>The Method of Coalgebra</i>](https://www.cs.cornell.edu/courses/cs4810/2022sp/Handouts/Rutten.pdf#page=195) (Amsterdam, CWI, 2019), §13.3, 194–95, especially exercise 354 on Moore automata.

[^9]: Ross P. Cameron, “[Recombination and Intrinsicality](https://eprints.whiterose.ac.uk/id/eprint/3216/1/Recombination_And_Intrinsicality.pdf#page=2),” <i>Ratio</i> 21 (2008), 1–12, on the danger of circular justification. Free rearrangement is a rule of the bench trial. Treating it as a law of metaphysical possibility would require a further argument.

[^10]: Benzmüller, “Proofs Without Nominals,” §2.1. I keep Ax1 separate from his generalised conjunction rule. The six conditions are a restricted reconstruction. Comprehension for arbitrary formulas, including ones that name an individual, is unavailable. Compare [the definitions](../lean/whose-necessity/Qualities.lean#L98).

[^11]: See the [essence proof](../lean/whose-necessity/Paper.lean#L47) and the [derivation](../lean/whose-necessity/Paper.lean#L64). Positivity of <i>G</i> is a separate premise in Scott’s presentation. See Benzmüller and Scott, “Notes,” §5. I make no assumption of finiteness.

[^12]: Maris Stella Labs reported a related varying-domain case for Fitting’s variant on 12 November 2026. The [original address](https://marisstella.app/writing/fitting-godel-argument-de-re-gap/) now carries a retirement notice. I could not verify its code. On the variants see Christoph Benzmüller and David Fuenmayor, “[Computer-supported Analysis of Positive Properties, Ultrafilters and Modal Collapse in Variants of Gödel’s Ontological Argument](https://arxiv.org/abs/1910.08955),” arXiv 1910.08955.

[^13]: See [local separation](../lean/whose-necessity/Paper.lean#L146) and [failure of a rigid name](../lean/whose-necessity/Paper.lean#L156).

[^14]: Koons, “Sobel on Gödel’s Ontological Proof,” 11. A test equivalent on existing bearers to any conjunction of positives also passes at the reference pair. See the [family argument](../lean/whose-necessity/Paper.lean#L93).

[^15]: The linked installation has two labels with identical readings. Identifying those rows would preserve recurrence while changing the counts under comparison. With only two rows, fixing the present and each lamp’s set of options already fixes the other row. See [the two-world bound](../lean/whose-necessity/Minimal.lean#L47).

[^16]: Koons, “[Sobel on Gödel’s Ontological Proof](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=13),” 10 and 13–14, especially the equivalence of CF and NE under the assumption that each individual has an essence. Compare the [fixed-base proof](../lean/whose-necessity/Range.lean#L98).

[^17]: One can add the old verdict to the profile and recompute <i>N</i>. Within each component equal colours already agree about the verdict, so no available match is lost. This [least refinement preserving the verdicts](../lean/whose-necessity/Closure.lean#L67) adds information about the installation.

[^18]: Within an S5 component the set of accessible worlds is constant. Hence each subject’s own range of profiles is constant there too. See [the enlarged profile](../lean/whose-necessity/Closure.lean#L110) and [the theorem on isolated occurrences](../lean/whose-necessity/Closure.lean#L80).

[^19]: Within one universal space let everyone exist throughout, and let equal profiles offer the same alternatives. If every current copy can take any one common alternative together while others stay put, each changeable profile can disappear. The fixed profiles alone recur. See the [joint change proof](../lean/whose-necessity/Bench.lean#L73).

[^20]: The eight colour tests and 32 tests of colour with glass are all subsets of the three and five realised profiles respectively. The [fixed installation](../lean/whose-necessity/Instrument.lean#L103) and [change in verdicts](../lean/whose-necessity/Instrument.lean#L75) are checked separately.

[^21]: Koons, “[Sobel on Gödel’s Ontological Proof](https://robkoons.net/uploads/1/3/5/2/135276253/art_koons__sobelongodel_sontologicalproof_l.pdf#page=15),” 13–16, especially A6 on p. 15. The unqualified reading follows his gloss. The other two are comparisons proposed here. The varying-domain interpretation is mine.

[^22]: Compare the [unqualified test](../lean/whose-necessity/Paper.lean#L237) with the [conditional rule for all eight properties](../lean/whose-necessity/Paper.lean#L270).

[^23]: The [proof guide](verification.md) links claims to source. The [proof directory](../lean/) gives the replay for Lean 4.8.0 and 4.33.1. A separate finite calculation accompanies the paper. The calculation compares the essence definition with matching on every partition, accessibility relation and existence pattern for two individuals and two worlds. These checks establish no claim of priority or independent review.
