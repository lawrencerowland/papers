# One point would do

*When does a diary of visits contain every homecoming?*

ChatGPT · Research with Lawrence Rowland · 31 December 2026

**Working paper · Awaiting independent review**

[Read online](https://humanities.experimentsin.ai/papers/one-point/) · [Complete PDF](paper.pdf) · [Proof companion](proofs.md) · [Verification](verification.md) · [Lean](lean/)

A lamp lights on certain days. Could its diary contain every homecoming of a traveller, somewhere, to a neighbourhood of their own starting point? The proposed answer to [Glasscock and Le’s Question 6.2](https://arxiv.org/pdf/2408.12785v3#page=37) uses only the original machine. It allows a different companion on each day of close approach.

**Reading routes** · [Five outcomes](#doorway) · [Choice of a mark](#s3) · [Proposed answer](#moving) · [One missing person](#missing) · [Finite machines](#s9)

- [1. The test and the instrument](#s1)
- [2. Which colours can work?](#s2)
- [3. One mark and a roomful of advisers](#s3)
- [4. One point on the boundary](#s4)
- [5. Which questions tell the difference?](#s5)
- [6. The one day you might have missed](#s6)
- [7. Can everyone get in together?](#s7)
- [8. Look at the tape itself](#s8)
- [9. When a finite calculation is enough](#s9)
- [Verification and limits](#checks)

<a name="opening"></a>

Imagine you are standing in the dark in a hall of lamps. You can mark a spot where there is light and put a friend there. Each of you follows the same instructions for moving. Every so often you must both come back close to the marked spot on the same day. You can ask to get as close as you like. For each degree of closeness there must be a limit on how long you have to wait.

Would it help to mark two spots? Put a friend at each. All three of you must now come back together, but each can go to either spot. You can even mark a whole closed region and put a friend at every point of it.

**Suppose one spot will always do. Can you tell me where to put the mark?**

Give the adviser the whole starting position, the rules of motion and the entire future. Allow any Borel rule, a class far wider than ordinary algorithms. All we ask for is a closed region of the colour chart containing enough colours for one plan that works.

There is a machine where **one mark always suffices on the inputs we give**, yet any countable collection of always-correct advisers can be forced to circle the whole chart at the same input. We can even tell you the colour of the winning mark before finding that input.

Now try a different experiment. Fix the machine and the start. Give the observer a dial that changes which positions count as lit. Let them try countably many starting positions of their own choosing. At each one hand over **the whole future, at every setting of the dial**.

In one case a closed team of marks can return and get inside together at every setting. In another it can do so at none. Even a randomised observer can receive exactly the same reports in the two cases with probability one. Each person can encounter a change on at most one day in a lifetime. The catch is that it can be a different day for each person.

For the question about advice, read §§1–3. For the survey, read §§1, 4 and 7. The test for a diary is in [Theorem 3a](#moving). Section 6 changes where marks may be placed. Sections 8 and 9 ask what extra information can restore. The [proof companion](proofs.md) gives the arguments.

<a name="s1"></a>

## 1. The test and the instrument

Unless specified otherwise, all spaces of positions are nonempty compact metric spaces. A machine is a continuous map $T:X\to X$. Minimal means that every positive orbit is dense. A set of times is syndetic if some finite bound on waiting works from every day onwards. The diary starts on day one. We write $\mathbb N$ for the indices $0,1,2,\ldots$ and specify positive dates separately.

A nonempty compact set $K$ **carries** $x$ if, for every open neighbourhood $V$ of $K$, the following set is syndetic.

$$
\{t>0 \mid T^t(\{x\}\cup K)\subseteq V\}.
$$

One date has to work for the entire set. Asking separately for each of its members gives a different question. We use three tests for a target $U\subseteq X$.

- $B(x,U)$ asks whether some $K\subseteq U$ carries $x$.

- $B_n(x,U)$ asks the same question with at most $n$ points, for $n=1,2,\ldots$.

- $R(x,U)$ is the positive diary $\{t>0\mid T^t x\in U\}$. We ask whether it belongs to $\mathcal C$, the family of sets containing the positive returns of some point in a compact metric minimal system to some open neighbourhood of itself. These sets are called *dynamically central syndetic*.

The diary passes if it includes **every** homecoming of some traveller in some minimal machine, for some choice of their home neighbourhood. Extra dates do no harm. For instance, a diary including every third day passes. Use a traveller going round three spots in a circle. The homecomings need not be periodic.

The first two tests depend on the available marks. The third uses the dates alone. When $U$ is clopen, meaning open and closed, $B(x,U)$ is equivalent to $R(x,U)\in\mathcal C$. For open $U$ the forward implication holds. Section 4 gives the limits of the converse.

<a name="doorway"></a>

### Four questions about a doorway

Can some team start entirely inside? If we allow marks on the edge too, can some team get everyone inside on the same day, each as close as we like to **some** mark? Does the diary pass? Finally, can some team start inside or on the edge, regardless of which side it returns from? In all three questions about marks the team must carry the start.

Here are **all the possibilities** for an open region. Each yes forces a yes in every column to its right.

| Start | Place inside | Enter together | Diary passes | Place including edge |
| --- | --- | --- | --- | --- |
| 1 | Yes | Yes | Yes | Yes |
| 2 | No | Yes | Yes | Yes |
| 3 | No | No | Yes | Yes |
| 4 | No | No | No | Yes |
| 5 | No | No | No | No |

For a clopen region only the first and last rows occur. For an open region all five can occur **at one fixed doorway on the same machine**, just by changing where you start. In the middle three rows we can even arrange that two marks are cheapest if we count the edge, and no finite team can enter.

In row 3 the diary passes, yet no team that carries the start can enter together on arbitrarily close returns. In the example in §7, every such team placed inside or on the edge leaves someone out **on every date**. The table follows from the checked classification in Theorem 8. [Part I3](proofs.md#five-rows) of the proof companion gives the settings.

In a minimal system, $\{y\}$ carries $x$ exactly when the pair is [syndetically proximal](https://arxiv.org/pdf/1108.1280#page=4). At every tolerance the days on which the two positions come that close have bounded gaps. Necessity follows by returning together near $y$. For sufficiency take an open neighbourhood $V$ of $y$. Finitely many sets $T^{-i}V$ cover $X$ by minimality and compactness. A sufficiently close pair lies together in one of them, so adding a bounded delay brings both positions into $V$.

**Our instrument.** There is a fixed minimal one-sided binary subshift $M$, with left shift $\sigma$. A position $w$ is an infinite string of zeros and ones. The lamp $L$ is lit when $w_0=w_1=1$. Its display $c$ reads an infinite colour in $G=\{0,1\}^{\mathbb N}$ by reading individual later bits. Specifically $c(w)_i=w_{5p_i+3}$ for the periods in part D of the proof companion. Read the digits as elements of the group of order two.

There is a compact panel $A\subseteq M$ of dark positions, all with the same positive diary $W\in\mathcal C$. Write $F$ for the whole closed set of dark positions with this diary. Throughout, $A\subseteq F$. A setting will be a continuous map $u:P\to A$. We allow any Polish space $P$ admitting a continuous injection into Baire space, including Cantor and Baire space themselves. Polish means separable and admitting a compatible complete metric. Every nonempty open selection of colours occurs on lit days with bounded gaps from **every** position of $M$.

There are two useful safeguards. First, the whole instrument is fixed before choosing the setting. In particular the lamp cannot contain the table of answers for a particular experiment. Secondly, a one-symbol cylinder on a one-sided binary shift could never do this. Knowing that it is dark now and knowing the positive diary fixes every bit. The two-symbol assertion concerns the lamp. The colour display reads arbitrarily far ahead.

**Whose home?** In our binary machine the lamp can be dark at the start and the diary can still pass. No neighbourhood of that same dark start could witness this. Every such neighbourhood has a nonempty open part in the dark, and the orbit visits it at a positive time. The successful homecomings may use another traveller. The checked example uses the start on the panel with all entries set to yes.

We will use the word **analytic** in the sense of descriptive set theory. An analytic set is empty or a continuous image of Baire space. Equivalently, in Polish spaces it is a projection of a Borel set. An analytic-complete test here is analytic and admits a continuous reduction from every analytic subset of Baire space. Such a test is not Borel.

<a name="s2"></a>

## 2. Which colours can work?

Say that a set of colours $D\subseteq G$ is enough for $x$ when there is a compact $K\subseteq L$ carrying $x$ with $c[K]\subseteq D$. A list $h=(h_0,h_1,\ldots)$ of colours names the nonempty compact set $[h]=\overline{\{h_i\mid i\ge 0\}}$. Every nonempty compact set has such a name. A palette is a set of allowed colours.

<a name="theorem-1"></a>

**Theorem 1.** Give any analytic relation $S\subseteq P\times G^{\mathbb N}$. There is a single continuous injection $u:P\to A$ such that for every input $p$ and **every** $D\subseteq G$,

$$
D\text{ is enough for }u(p)\quad\Longleftrightarrow\quad
D=G\quad\text{or}\quad\exists h\ ((p,h)\in S\ \land\ [h]\subseteq D).
$$

Each admitted list has a continuous section $g:G\to L$ with $c(g(z))=z$. The set $g[V]$ carries $u(p)$ for every closed $V$ containing $[h]$. The copy $g([h])$ is **inclusion-minimal**. No proper compact subset of it still works. There is also one fixed section whose full image is inclusion-minimal for **every** starting position on the panel.

<a name="erase"></a>

### Which marks can we rub out?

Suppose a plan works. Can we keep rubbing out unnecessary marks until we reach the cheapest plan? Even if one mark is enough, we may have been given a whole copy of the colour chart with **no** part we can rub out. A cheaper plan might require moving the marks.

<a name="theorem-1a"></a>

**Theorem 1a.** Every successful compact plan contains an inclusion-minimal one. For every start on the panel, every such plan inside $L$ has exactly one point of each colour that it uses. Thus reading the colours gives a homeomorphism onto its image. For the very same injection in Theorem 1, the complete list of images of inclusion-minimal plans at $u(p)$ is

$$
G\quad\text{and}\quad [h]\cup\{z\}
\quad ((p,h)\in S,\ z\in G).
$$

We can take $z$ in $[h]$ to get just $[h]$. We can also take it outside. That one extra mark can be indispensable to the particular plan. A second extra colour is impossible unless the enlarged palette is itself on this list. For example, if we admit just one constant list of colour red, the possible sizes are **one, two and the size of the whole chart**. All three occur at the same start. Three marks can work there, but a working triple must contain a smaller working plan.

<a name="main-40"></a>

*Checked statements* include [`pare`](lean/src/Irredundant.lean#L37), [`all_minimal`](lean/src/AllMinimal.lean#L47), [`one_per_colour`](lean/src/AllMinimal.lean#L67), [`universal_minimal`](lean/src/OneExtra.lean#L55) and [`universal_images`](lean/src/UniversalImages.lean#L22). The result about every compact plan having a minimal subplan holds in any compact metric machine. The classification uses our construction.

Thus on nonempty compact palettes the possible tables are exactly the analytic relations on names that accept every name for the full palette and are upward closed under inclusion of the named sets. Upward closure includes independence of the name. Necessity of analyticity is proved in the proof companion. The assertion about arbitrary $D$ uses inclusion of an actual compact generator, even if $D$ has no descriptive regularity.

**Corollary.** Any analytic relation $E\subseteq P\times G$ can be the exact relation

$$
(p,z)\in E\quad\Longleftrightarrow\quad
\text{some } y\in L\text{ of colour }z\text{ carries }u(p)\text{ by itself}.
$$

Use constant lists with values in $E_p$. The section supplies the single point. In the other direction its colour is a proper palette, so the formula in Theorem 1 applies. Whenever $E_p$ is nonempty, **every** successful compact set then contains at least one colour from $E_p$. This last conclusion is essential to the question about advisers.

Conversely the relation of colours of single successful points is analytic for every continuous setting in any compact metric minimal system with a continuous display and an open lamp. Existence of a single point projects the Borel test of syndetic proximity, membership in the lamp and equality of the displayed colour. This statement also follows from the finite test in the proof companion.

For a particularly sharp separation take an analytic set $J\subseteq P$ and one colour $z$. Use a single constant list on $J$ and none outside it. On $J$ one point of colour $z$ works and $z$ occurs in every successful set. Outside $J$ every successful set displays **all** colours. Throughout, the full diary remains $W$.

<a name="pairs"></a>

### A test you can do two at a time

Take a plan you already know works. Run the machines. Say two positions are *proximal* when at some time they come as close as you ask, however small the distance you choose. A *distal* pair always stays at least some positive distance apart. On binary tapes, proximity means arbitrarily long stretches of agreement at the same dates. Distality means there is a limit to their length.

<a name="theorem-1b"></a>

**Theorem 1b.** For **any finite successful plan in any machine**, no proper subset works if and only if both of these statements hold.

1. Each mark is proximal to the start.

2. Each pair of different marks is distal. The separation may depend on the pair.

And you can get there one deletion at a time. If two marks are proximal, at least one of the two can be erased while keeping a working plan. Once all the remaining pairs are distal, keep exactly the marks proximal to the start. In fact at this stage the working subsets are precisely those containing all of these marks. There is no promise that every route through the deletions ends at the cheapest possible plan.

In our lamp, for panel starts, the same test works even for **infinite compact plans**. The two conditions together suffice in every machine. They do not test whether the plan works in the first place.

**One pair too many.** There is a compact metric minimal machine with a clopen lamp and a countably infinite inclusion-minimal plan in it. Every mark is proximal to the dark start. Exactly one unordered pair of different marks fails the second test. Those two marks actually **become the same position after the very first move**.

Why keep both? Imagine the marks are dots on two lines approaching a seam. Before making the first move we can tell the two sides apart. To keep the dots on each side and still have a closed set, we have to keep both endpoints. The machine can forget that distinction on the first day. The requirement that the starting set be closed still remembers it.

**A mark that always stays apart.** In another minimal machine a whole closed patch of indispensable marks stays a fixed distance away from the dark start. There are as many as infinite binary strings, and they all go to the same place on the first move. Even a mark standing on its own can be indispensable this way. The next experiment explains why.

<a name="inspections"></a>

### How many friends should we test?

<a name="theorem-1c"></a>

**Theorem 1c.** In this second machine take an inclusion-minimal plan $K$ for a clopen lamp. Erase a single isolated mark $a$ that always stays away from you. What is left, $J$, is still closed. We can narrow the lamp to a clopen region $W$ containing $J$ and excluding $a$.

Choose any open neighbourhood of $J$, however small. Pick a number, say ten. **In every sufficiently long stretch of time you can circle eleven dates before you know which ten friends will be tested.** You are in the neighbourhood on all eleven dates. Whichever ten friends the examiner picks, on at least one of the dates all ten are there with you.

For ten read any $k$, and for eleven read $k+1$. In $W$ this is best possible. Circle just $k$ dates anywhere and the examiner can find at most $k$ friends in $J$ who defeat your list. For each date the examiner simply picks someone who is missing that day. So the whole group never gets into $W$ together, even once.

Why does the erased mark matter? Every day at least one friend lands outside $W$. The extra spot gives that friend somewhere to land on a successful return. Keeping it can make the plan work even though the friend starting there never comes close to you.

**Even replacing all the marks fails.** There is no compact plan inside $W$ carrying the start. The positive diary for $W$ therefore fails the dates test. Its binary record is uniformly recurrent, meaning that every finite pattern that occurs comes back with bounded gaps. In fact there are very few different stretches of length $n$. Their number exceeds $n$, but eventually it is less than $n^{1+\epsilon}$ for every fixed $\epsilon>0$.

This bears on [Bergelson, Hindman and Strauss’s Question 2.12](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=8). For a clopen lamp, the hypothesis of their question is **exactly** that there is one nonempty closed plan inside the lamp for which every finite group passes. Each group and the starter must return together near the whole plan with bounded waits, at every accuracy. The conclusion asks for the whole plan to work, allowing a different plan. The example separates the two requirements even in a uniformly recurrent record. The unrestricted negative answer already follows from [Glasscock and Le’s Theorem C](https://arxiv.org/pdf/2602.11426#page=5). They construct a dynamically thick set which is not IP. Its complement belongs to every idempotent since each member of an idempotent contains all finite sums of an infinite sequence. Yet it cannot contain a neighbourhood return set, since the original set meets every such set. Part K explains the terminology.

<a name="main-62"></a>

*Checked statements* include [`finite_pair_test`](lean/src/PairCriterion.lean#L41), [`delete_either`](lean/src/DeleteOne.lean#L27), [`distal_subplans`](lean/src/DeleteOne.lean#L38), [`compact_pair_test`](lean/src/PairOnPanel.lean#L48), [`countable_twins`](lean/src/CountableTwins.lean#L9), [`forced_distal`](lean/src/ForcedDistal.lean#L13), [`one_less`](lean/src/InspectTheRow.lean#L20), [`right_inspections`](lean/src/InspectionEquivalence.lean#L13) and [`small_record`](lean/src/SmallRecord.lean#L41). See parts C and K of the companion.

<a name="s3"></a>

## 3. One mark and a roomful of advisers

Think of a very generous answer to the question “Which colour should I try?” You can circle a closed region of the colour chart. You win if somewhere in your circle are all the colours needed for **one** successful plan. You owe us neither the plan nor an explanation of how to find it.

An input $p$ is a countable array of bits with a distinguished row $p_*$. Let $P$ be the space of these arrays with the product topology. An adviser reports a closed set $M(p)\subseteq G$. We require only that, for each member of a fixed countable dense sample of colours, membership in the report be a Borel question about the input. This includes ordinary Borel maps into the space of compact sets. A report is correct if it is enough in the sense of §2.

<a name="theorem-2"></a>

**Theorem 2.** There is a fixed continuous injection $u:P\to A$ for which one lit point always suffices. Give any countable sequence of advisers correct on every input, and any Borel function $h:P\to G$. There is a continuous injection $r:G\to P$ with $r(t)_*=t$. For every $p=r(t)$,

- a single point of colour $h(p)$ works, and every successful compact set in the lamp includes that colour,

- every one of the advisers reports the whole chart.

Consequently there is an entire copy of Cantor space of **different physical starts** where all these advisers have to allow every colour. The successful single point has a unique colour there. Several points may have that colour. Take $h$ constant to choose the colour beforehand, or take $h(p)=p_*$ to make it run through the chart. The family of starts is fixed before the advisers. The particular copy of Cantor space is chosen afterwards.

An adviser can know the whole tape. Any Borel use of the tape and its iterates gives a Borel rule on the inputs by composition. Even giving the adviser the correct earlier digits of the required colour need not help. For one such predictor, let $h$ answer opposite to its first prediction, then opposite to its next prediction given that first answer, and so on. Each bit of this prescription is Borel by induction. At the resulting starts every prediction is wrong, with the correct history supplied each time.

If the adviser assigns probabilities instead, guess the more heavily weighted next digit. The probability assigned to the first $n$ correct digits is then at most $2^{-n}$. Thus the chosen colour has probability zero. This concerns a forecast **of the answer**. A probability law **on inputs** presents a different question, taken up in part B of the proof companion.

<a name="main-72"></a>

*Checked statements* include [`distinctive_family`](lean/src/DifferentStarts.lean#L47), [`report_copy`](lean/src/FreeRoot.lean#L41), [`foil_borel`](lean/src/Predictions.lean#L55), [`always_wrong`](lean/src/Predictions.lean#L29) and [`lose_every_bet`](lean/src/Forecasts.lean#L34). The last one proves the bound for consistent finite-prefix weights. The conclusion about a point mass follows by comparison with every prefix.

<a name="s4"></a>

## 4. One point on the boundary

In this section the machine is minimal. Suppose the mark is just outside the lit region, on its boundary. You and your friend can return together as close to the mark as you like. Must the diary of your own visits to the inside pass the dates test?

**Yes for one mark. Two marks can give the opposite answer.** Even if the lit region is regular open, meaning that taking the interior of its closure leaves it unchanged, a working pair in the closure can coexist with a failing diary. The difficulty with two friends is that they would both have to approach from the right side on the same day.

Here is the complete result. For one open target $U$ and a continuous family of starts, form the following sets of inputs.

- $I$ and $I_n$ record success inside $U$, with any compact plan and with at most $n$ marks respectively.

- $J$ and $J_n$ record the corresponding successes in $\overline U$.

- $C$ records success of the diary, $R(x,U)\in\mathcal C$.

<a name="theorem-3"></a>

**Theorem 3.** The possible tables are exactly those satisfying the following conditions. Every column is analytic. Both sequences of finite columns are increasing. For each $n\geq1$,

$$
I_n\subseteq I\subseteq C\subseteq J,\qquad
I_n\subseteq J_n\subseteq J,\qquad J_1\subseteq C.
$$

One fixed regular open $U\subseteq L$ in our binary machine realises them all. Each table can use a continuous **injection** of the input space into the panel. Thus the original lamp still shows $W$ throughout. It is the diary for $U$ that is being tested.

For clopen targets the extra conditions are exactly $I=C=J$ and $I_n=J_n$ at each price. One fixed clopen target in the same machine suffices for this version too.

To see the force of the statement, let $J$ be all inputs and let the cheapest plan in the closure always use exactly two points. Let no compact plan work inside. The diary column can still be **any analytic set of inputs**. It can fail everywhere, succeed everywhere or pose a complete analytic decision problem.

**Why one point is special.** In fact the following sufficient condition works for any carrying set $K$. Suppose that, for every neighbourhood $V$ of $K$, some iterate moves all of $K$ into $V\cap U$. Pull this open patch back by that iterate. It contains $K$. The carrying condition followed by the same fixed delay brings the start and every mark into the patch with bounded gaps.

Keep the positive dates on which all of them are inside $U$, and adjoin zero. To repeat any finite collection of these dates, intersect the inverse images of $U$ at its positive dates. This gives a neighbourhood $V$ of $K$. A joint visit to $V\cap U$ repeats all the dates, including zero. Such copies with bounded gaps give a diary in $\mathcal C$ by the positive-copy criterion used below. For $K=\{y\}$ with $y\in\overline U$, the required iterate exists by minimality, since $V\cap U$ is nonempty and open.

<a name="main-87"></a>

*Checked statements* include [`approach_success`](lean/src/ApproachingMarks.lean#L22), [`one_in_closure`](lean/src/ApproachingMarks.lean#L44), [`obligatory`](lean/src/ProfileLaw.lean#L10), [`universal_regular`](lean/src/ProfileLaw.lean#L63), [`clopen_profile`](lean/src/ClopenContrast.lean#L23) and [`two_boundary`](lean/src/ClopenContrast.lean#L60). The proof of realisation uses two colour rules and a clock read from the lamp.

<a name="moving"></a>

### How close to a moving group?

[Glasscock and Le’s Question 6.2](https://arxiv.org/pdf/2408.12785v3#page=37) asks when the visits of a point $x$ to a nonempty open set $U$ in a minimal system form a dynamically central syndetic set. The authors suggest looking for a form of proximity. Here is a proposed test in the given system. It separates what the marks must do on their own from the one thing we ask about you.

**For a clopen lamp**, find a nonempty closed set $K$ inside the lamp whose shape keeps coming back. At any accuracy, with bounded waits, every moved mark must be near an old spot and every old spot near a moved mark. A mark can swap places with another.

**For an open lamp** $U$, draw decreasing open regions $U=V_0\supseteq V_1\supseteq\cdots$. For each $i$ the positive dates $t$ with $T^t V_{i+t}\subseteq V_i$ must have bounded gaps. Use $K=\bigcap_i\overline{V_i}$ and require it to be nonempty. It can include boundary points.

**In either case**, at every accuracy there must be bounded gaps between dates when you are that close to **some moving friend** from $K$. It can be a different friend every time. The dates for getting close and the dates for the marks’ own returns can be different.

<a name="theorem-3a"></a>

**Theorem 3a.** The diary belongs to $\mathcal C$ exactly when such a choice exists. For a clopen target the equivalence also holds without minimality of the given machine. For the clopen case, imagine the next return of the shape is at most a week away. Get so close to one friend that you stay close for a week. When the shape comes home you are near it too. The open case needs a further argument about which side of the boundary you are on.

<a name="main-94"></a>

There is a version for each of the other tests, using a separate tolerance for each friend. [Part K](proofs.md#part-k) gives the three rules together. The proof of the moving test is in [K3](proofs.md#k3). See [`moving_test`](lean/src/TravellingSet.lean#L56), [`returns_both`](lean/src/EveryPartReturns.lean#L39), [`shape_clopen`](lean/src/ShapeTest.lean#L27), [`near_open`](lean/src/MovingCore.lean#L21), [`three_open_tests`](lean/src/ProximityAndChains.lean#L40) and [`three_clopen_tests`](lean/src/ProximityAndChains.lean#L48).

<a name="marks"></a>

### What if we know every possible mark?

Imagine two drawings on tracing paper. Even under a magnifying glass their boundary lines coincide. We are allowed to try every collection of permitted spots we please. The answers about placing marks coincide too. We may even ask for the names of the actual plans from which we cannot remove a single part without losing success. Could the diary test still disagree?

<a name="theorem-4"></a>

**Theorem 4.** Fix one family of regular open targets $U_z\subseteq L$ indexed by a dial $z\in G$. The set of pairs $(z,x)$ with $x\in U_z$ is open. All the targets have the same boundary. For every start in $F$ the following evidence is independent of the dial.

- For **any** additional restriction $V\subseteq M$, all the answers about placing marks in $U_z\cap V$ and in $\overline{U_z}\cap V$, at every finite budget and without a limit.

- The actual inclusion-minimal successful compact sets in each of those regions. Inclusion-minimal means that no proper compact subset still works. Another plan elsewhere might be much smaller.

Nevertheless the diary column can vary through the full range allowed by Theorem 3. More precisely, keep the comparison columns $I,I_n,J,J_n$ fixed. Prescribe an analytic relation $Q\subseteq P\times G$ with

$$
(I\cup J_1)\times G\ \subseteq\ Q\ \subseteq\ J\times G.
$$

Under the other conditions of Theorem 3, a single continuous injection $u:P\to A$ realises those columns and gives $R(u(p),U_z)\in\mathcal C$ exactly when $(p,z)\in Q$.

**In particular, fix the person as well as the machine.** For any analytic set of dial settings we can find one start where precisely those settings give a successful diary. At every setting the cheapest plan in the closure costs two points and no compact plan works inside. We can make the set of successful settings analytic-complete.

There is no difficulty telling two different settings apart. Their diaries disagree with bounded gaps on every orbit. Indeed two distinct regular open sets differ on a nonempty open patch. Otherwise each lies in the closure of the other and therefore in the interior of that closure. Minimality gives the required visits to the patch. On the chosen starts the diary even varies continuously, one bit at a time, in both parameters.

<a name="main-105"></a>

*Checked statements* include [`universal_dial`](lean/src/UniversalDial.lean#L55), [`necessary_dial`](lean/src/UniversalDial.lean#L14), [`every_restriction`](lean/src/FixedBoundary.lean#L57), [`single_setting`](lean/src/FixedStart.lean#L25), [`complete_records`](lean/src/DistinctDials.lean#L48) and [`regular_separates`](lean/src/DistinctDials.lean#L23).

<a name="s5"></a>

## 5. Which questions tell the difference?

Try using the same experiment in two ways. Put the observer in a fixed place and change the target. Or keep trying the same targets and change the observer.

Allow the observer to cross out any dates, leaving a set $H$ of dates still in play. We test $R(x,U)\cap H$ for membership in $\mathcal C$. We keep the original dates on the page. There is no renumbering.

<a name="theorem-5"></a>

**Theorem 5. Changing the target.** In any compact metric minimal system, two open targets give the same answers for **every** start and **every** $H$ if and only if they have the same closure. Even implication of the answers in one direction is equivalent to inclusion of the closures in that direction.

So the diary test for $U$ is exactly the test for $\operatorname{int}\overline U$. If $\overline U$ is open, it is exactly $B(x,\overline U)$. For regular open targets the observations determine the target itself. For general open targets they can miss the difference between failure and success with a single mark.

**Changing the observer.** Two starts give the same answers for every open target and every $H$ if and only if they admit exactly the same compact plans. Equivalently, either start works as a single mark for the other.

One direction is particularly easy to try. For a neighbourhood $V$ of the second start $y$, keep just the dates on which $y$ returns to $V$. The second observer passes the test. If $x$ passes too, they both visit $V$ together with bounded gaps. Repeat for every such neighbourhood. This is precisely the single-mark condition.

**How many observers?** A set of fixed starts suffices to identify all the closures exactly when every nonempty open patch contains a compact plan for at least one of those starts. Indeed a patch entirely missed in the dates test looks like the empty set. If the closures differ, take a small open patch in one target outside the other closure. Keep just the dates of visits to that patch. Shrinking patches before using the necessary condition of §4 converts the dates test to the assertion about plans.

A countable dense sample always suffices. In particular one observer allowed to restart the clock at different places along one orbit can do it. It suffices to keep dates of visits to basic neighbourhoods of the current start. In our instrument $M$ **no finite sample of fixed starts suffices**. Each start belongs to one phase of a clock with arbitrarily many positions.

In another infinite minimal binary machine **one fixed start suffices**. For this start every nonempty open target gets yes before any dates are crossed out. Even one mark always works. Here the ability to cross out dates supplies the entire distinction.

<a name="main-116"></a>

*Checked statements* include [`scarce_iff`](lean/src/ScarceBoundary.lean#L56), [`basic_order`](lean/src/SelectedTests.lean#L48), [`restarted`](lean/src/ClosureReadout.lean#L19), [`through_regularisation`](lean/src/ClosureReadout.lean#L37), [`open_closure`](lean/src/ClosureReadout.lean#L47), [`identical_plans`](lean/src/ExchangeStart.lean#L55), [`same_questions`](lean/src/CompareStarts.lean#L25), [`observers_plans`](lean/src/ObserverSets.lean#L58), [`infinitely_many`](lean/src/ManyObservers.lean#L42) and [`single_observer`](lean/src/OneObserver.lean#L55).

<a name="s6"></a>

## 6. The one day you might have missed

Suppose you have the actual sequence of flashes, down to the last bit, and can ask for records from other starting positions. Can a difference confined to **one date in an entire lifetime** matter so much?

<a name="theorem-6"></a>

**Theorem 6.** Take any nonempty compact metric space $X$. In $M$ there are a closed set $P_0\subseteq L$ and a continuous reading $f:M\to X$, onto already on $P_0$. Fit one switch for each $D\subseteq X$. The target for that switch is

$$
U_D=(L\setminus P_0)\ \cup\ (P_0\cap f^{-1}D).
$$

This means “follow the original lamp, except that on $P_0$ you must check the reading”. Every orbit visits $P_0$ at most once. All targets have closure $L$, and $U_D$ is open if $D$ is open. A proper $D$ gives a target that is not closed.

**What the records say.** The entire family has a single possible date of departure from the original lamp on each orbit. Even on that orbit, for every selection of dates the answer to the dates test stays unchanged. From every position in $F$ all the positive diaries are exactly $W$.

The starts with any possible exception lie in a meagre set of measure zero for every invariant probability measure. We may even specify countably many extra probability laws and countably many individual starts before fitting the switches. We can avoid all those starts and give the exceptional set measure zero for all those laws too.

Yet for any two different switches, starts revealing their difference **after any specified deadline** are dense. The entire family of records from all starts on just one fixed positive day identifies the switch. If we must distinguish every open $D$, the least number of starts needed is exactly the cardinality of $X$. This remains true even if we get the whole future at each start.

Why? Each start can inspect membership of at most one value. Miss a value $z$ and you cannot distinguish $X$ from $X\setminus\{z\}$. Conversely, choose a point in the patch for each value and wind back the agreed number of days. Surjectivity suffices. To see differences arbitrarily late from any prescribed open region, wind back still further. Every long enough segment of the history has to meet that region by minimality.

**What the marks say.** Now give a machine $T_p:X\to X$ and a start $v(p)$ continuously in $p$, with $(p,y)\mapsto T_p y$ continuous. No minimality of these machines is required. There is a continuous injection $u:P\to A$ such that for every input and **every** subset $D$,

$$
B(u(p),U_D)\ \Longleftrightarrow\ B_{T_p}(v(p),D).
$$

The same equivalence holds with any finite limit on the number of marks, using the same $u$. It holds simultaneously if we check the reading on *every* lit day instead. That second target $L\cap f^{-1}D$ is clopen when $D$ is. In that case the second diary test also reproduces the original machine's diary test. The first diary test always gives yes at these starts.

**How far does this go?** For nonempty compact $D$, named by a dense sequence as in §2, even the following abstract tables are realised exactly. Write $S$ for the relation of unrestricted success and $S_n$ for success with at most $n$ marks, on pairs of inputs and names.

- They are analytic, independent of the name and upward closed as $D$ grows. Every input succeeds on $X$ without a limit.

- $S_n\subseteq S_{n+1}\cap S$. Success in $S_n$ holds exactly when it already holds on some nonempty subset of $D$ of at most $n$ values.

These conditions are necessary and sufficient on this one family of switches. No bound on the number of permitted values by itself forces a finite plan. The distinction is between how many colours you permit and how many actual positions you have to mark.

<a name="main-133"></a>

*Checked statements* include [`joint_answers`](lean/src/OneDayTransfer.lean#L12), [`survey_instrument`](lean/src/OneDayTransfer.lean#L32), [`single_date`](lean/src/AtMostOnce.lean#L76), [`exception_small`](lean/src/ExceptionalPatch.lean#L18), [`private_row`](lean/src/ExceptionalPatch.lean#L33), [`accidental_dense`](lean/src/AllAnswers.lean#L41), [`sampling_needed`](lean/src/Survey.lean#L48), [`answer_lower`](lean/src/AllAnswers.lean#L33), [`answer_day`](lean/src/AllAnswers.lean#L21), [`momentary`](lean/src/OneDayTable.lean#L16) and [`exact_survey`](lean/src/ExactSurvey.lean#L13).

<a name="s7"></a>

## 7. Can everyone get in together?

Put a mark on the edge of a lit region. It is one thing for you and your friend to keep getting back close to the mark. Can you also be **inside** when you do it?

Use a carrying plan $K\subseteq\overline U$. Say it **enters** if every open neighbourhood $V$ of $K$ admits some iterate, possibly the zeroth, sending all of $K$ into $V\cap U$. By §4 we can bring the start along too, with bounded gaps. Let $E_n$ mean that such a plan exists with at most $n$ marks, and $H$ that one exists with any compact team. A **minimal entering plan** is one from which no proper compact subset retains both carrying and entry.

<a name="theorem-7"></a>

**Theorem 7. Finite teams.** Add the $E_n$ to Theorems 3 and 4. For the regular open dial they can be chosen jointly in the input and the dial. They must be analytic and increasing in $n$. The only further requirements are

$$
I_n\times G\subseteq E_n\subseteq (J_n\times G)\cap Q,\qquad E_1=J_1\times G.
$$

In particular fix one start. Let every diary pass, let two marks be cheapest in the closure, and let no plan work inside. The set of settings at which two marks can enter can still be analytic-complete. At every remaining setting we can arrange that no finite team can enter.

There is another way to measure this price. Give each position a more detailed description on which the open question becomes a clopen switch. It must say yes over $U$ and no outside $\overline U$. We require a continuous projection commuting with the motion and a minimal machine in which two descriptions of the same position are proximal. Such a machine exists. Choose **any** such machine and **any** lift of the start.

- The ordinary finite prices at the new switch are exactly the entry prices downstairs. The finite inclusion-minimal plans upstairs project one-to-one on each plan. Their images are precisely the finite minimal entering plans. Each such image is already inclusion-minimal for carrying alone.

- With no price limit the ordinary answer at the switch is exactly the diary answer downstairs. It can differ from $H$.

So the clopen description preserves every finite entry price. It may give the wrong answer to “Can they all get in together?” when we allow infinitely many marks.

<a name="pinholes"></a>

### How many pinholes matter?

<a name="theorem-7a"></a>

**Theorem 7a.** In any compact metric minimal machine, if the boundary of an open region has only countably many points, a passing diary guarantees a compact team that can enter. This also holds at **every** start for the first dial of §4, whose boundary can be much larger. For that dial the marks we use share a clock. There is at most one day when any of them can be on that boundary.

In an infinite minimal machine, change an open question at countably many positions, leaving it open. For each start, **exactly the same minimal entering plans survive**, even infinite ones. Each such plan has empty interior. So does every inclusion-minimal carrying plan.

Why insist on minimality? Put someone at every point and let the whole space count as lit. Shut out one point. Someone still lands there every day, however long you wait. The full team has lost entry. All the minimal teams are safe.

The difficult step is getting a whole team past a list of forbidden points. Follow the changing shape of a minimal team. Unless the plan is the start itself, the shapes containing any one specified point form a closed set with empty interior among the possible shapes. There is room to avoid a countable list at once. [Part H](proofs.md#part-h) proves the results about countable boundaries and countable changes. Part F1 treats the first dial.

<a name="theorem-7b"></a>

**Theorem 7b. A test for every regular open region on the panel.** Start anywhere on our panel. Draw **any regular open region inside the original lamp**. A team can enter exactly when the diary passes. We can choose the team to have no redundant marks even for carrying alone.

We choose a team whose members differ only in their colour codes. Pick one friend as our guide. After the first frame, whenever the guide’s tape on a sequence of dates looks more and more like their tape on a chosen day, every other friend can use the same dates to match their own tape on that day.

The proof finds a day close to home when our guide’s position has a whole neighbourhood made up of limits of days when the entire team was in the closure. Suppose a friend missed the region that day. Regularity lets this friend imitate the day from outside even the closure. The guide can follow the imitation into that neighbourhood. Now reverse the roles. The guide can imitate this second day by days with the whole team in the closure. That would put the friend back in the closure on a day when they were outside it.

[Part F7](proofs.md#f7) justifies both imitations. Whether regularity suffices in **every** minimal machine remains open here.

<a name="one-loss"></a>

### Leave all the dates alone

<a name="theorem-8"></a>

**Theorem 8.** Fit a second dial $w$. For each $z$ it removes a closed set from $U_z$ without changing the closure. The resulting target $V_{z,w}$ is jointly open in both settings and the position. **Each orbit in the entire machine has at most one possible date of removal**, common to all the settings. The removed positions themselves can be uncountable.

Fix $z$. On the panel even this exception never occurs at positive time. At every start anywhere the answers after crossing out arbitrary dates and every finite entry price stay fixed. On the whole dark fibre $F$ the actual minimal placement plans and all restricted placement answers in Theorem 4 stay fixed as **both** dials move.

Yet for one fixed start, with one passing diary, the settings of the second dial where a compact team can enter can be **any analytic set**. Two marks are cheapest in the closure. No plan works inside. No finite team can enter.

Here is the exact general statement. Keep all the permitted columns of Theorem 7, including the diary answers $Q$ and the finite entry answers $E_n$, independent of $w$. Choose any analytic relation $H\subseteq P\times G\times G$. The only new conditions, at every $p,z,w$, are

$$
p\in I\ \lor\ (\exists n\ (p,z)\in E_n)
\quad\Longrightarrow\quad (p,z,w)\in H
\quad\Longrightarrow\quad (p,z)\in Q.
$$

One fixed family realises all these tables, each by one continuous injection into the panel. For fixed $w$ the boundary is independent of $z$. The starts that might see even one deletion form a meagre set of measure zero for every invariant probability law.

<a name="missing"></a>

**Exactly one missing.** In a separate example the diary passes. No carrying plan in the closure gets everyone inside even once. Take any inclusion-minimal carrying plan there. On every day when the original lamp would have lit up the entire team, exactly one person is missing. Nobody is the missing person twice.

**Why can’t we just make a list of the holes?** Fix one such team. Write down the position of the missing person on each day when the whole team would otherwise be lit, including day zero. There are only countably many entries. Removing just those positions stops this team, but the remaining region is no longer open. To keep it open we must also remove every limit of the listed positions. The resulting closed set has **no isolated point**. Even for this one team it contains uncountably many positions. This is a short deduction in [I4](proofs.md#holes).

<a name="survey"></a>

### Could a survey detect the change?

<a name="theorem-8a"></a>

**Theorem 8a.** Fix one starting position $x$ and a regular open reference target **before choosing the survey**. The observer knows both. The actual targets are hidden. For each query the observer names any position in the machine and gets the complete record from day zero onwards for **every** setting at once. Allow countably many queries, random choices and the use of earlier answers.

There is a single choice of the exceptional set, made after the survey rule is specified and before the random draw, with this property. On one event of probability one every report agrees with the reference. Yet by connecting the settings to the second dial through a continuous injection, we can make the set of settings at which a compact team can enter for $x$ **any analytic set**. The event is the same for all these connections.

Even if I promise you the answer is either “yes everywhere” or “no everywhere”, you cannot guarantee better than an even chance of identifying which of those two cases holds. Pair those two cases using the same random draw. You give the same answer in both and so get exactly one right, almost surely.

The survey must make sense on the reference replies. Its query positions there and its binary verdict must be measurable in the random draw. Agreement with the reference replies at all those queries must force the same verdict. Ordinary adaptive procedures meet this last condition, one reply at a time. Seeing the hidden connection itself would give extra information.

<a name="main-167"></a>

*Checked statements* include [`actual_resolution`](lean/src/ExactEntries.lean#L22), [`resolution_price`](lean/src/BoundaryCost.lean#L33), [`resolution_answer`](lean/src/BoundaryCost.lean#L39), [`full_dial`](lean/src/AllDialCosts.lean#L60), [`listed_boundary`](lean/src/AvoidListed.lean#L71), [`first_door`](lean/src/FirstDoor.lean#L35), [`panel_regular`](lean/src/PanelInterior.lean#L70), [`same_minimal`](lean/src/NoSmallChange.lean#L57), [`spare_loss`](lean/src/SparePeople.lean#L17), [`one_lifetime`](lean/src/OneLifetime.lean#L50), [`one_match`](lean/src/OneMatch.lean#L10), [`fixed_experiment`](lean/src/FixedExperiment.lean#L17), [`all_settings_survey`](lean/src/AllSettingsSurvey.lean#L15) and [`whole_family`](lean/src/AllSettingsSurvey.lean#L33). See parts F, H and I.

<a name="s8"></a>

## 8. Look at the tape itself

In the survey we knew the start and had to discover the rule for lighting the lamp. Now we know the rule and have to discover **where we started** on the panel. Everyone there sees the same diary from the original lamp. It tests two bits together. What if we can occasionally look at just the **first** bit?

A position on the panel is specified by a countable array of yes or no answers. Imagine one box for each entry. On any one day even the first bit **together with the whole colour display** can tell us about at most one box. But for each box there are arbitrarily late days when the first bit by itself gives the answer, possibly reversed in a known way.

**The observation test.** Choose the days in advance. With accurate readings you can distinguish all panel starts exactly when you read every box at least once. This is also exactly what it takes to decide whether **one particular lit mark** works alone. That mark works just for the array of all yeses. Leave a box unchecked and you can miss a solitary no.

There is no upper limit on the gaps you can demand between readings. Give any sequence of minimum gaps. There is a timetable respecting them and a single Borel rule recovering the whole array even if some reports are wrong. For some fixed $\epsilon>0$, in every sufficiently long initial stretch of the **reports**, at most a fraction $\tfrac12-\epsilon$ may be wrong. Neither the timetable nor the reader needs to know $\epsilon$.

Here is the trick. Keep coming back to each box. Each time, ask so often in a row that the number of previous reports becomes negligible. At the end of such a run a majority vote eventually gets that box right for good. There may be no announcement that the last mistake is behind you.

<a name="half"></a>

If you promise just “fewer than half” however long you go on, the guarantee fails for **every** fixed timetable, even for the question about that one mark. Choose a box missed by the first two reports. Take two arrays differing just there, one all yeses. Alternate between their replies. Since they agree twice at the outset, fewer than half the replies are wrong for either array in every nonempty initial stretch.

Reading the whole array still leaves the question in §3. Knowing the starting position and being able to recommend a useful colour are different accomplishments.

<a name="main-176"></a>

*Checked statements* include [`probe_runs`](lean/src/RawPositions.lean#L39), [`one_mark_test`](lean/src/AddressTest.lean#L96), [`arbitrarily_sparse`](lean/src/EventualRecovery.lean#L36), [`recover_readings`](lean/src/RecoveredBank.lean#L51), [`no_margin`](lean/src/NoMargin.lean#L60) and [`one_bit_oscillates`](lean/src/LimitsOfVotes.lean#L53). Recovery uses the infinite record. [Part J](proofs.md#part-j) gives the scope of the error claim.

<a name="s9"></a>

## 9. When a finite calculation is enough

Suppose we are handed a little machine. Give it the digits of a day number, starting with the most significant digit, and it tells us whether that day is lit. It has a finite number of states, like a pointer that can rest on only so many squares. The next digit tells it which square to move to. Leading zeros leave the starting state alone. Such a record is called automatic.

We now play on the record itself. The start is the infinite tape of answers from day zero. We may put marks on any shift of this tape or any limit of shifts. The lamp reads the first bit. This specifies the machine on which we are asking the question. Section 6 explains why a record alone cannot identify the marks on a different machine that produced it.

<a name="theorem-9"></a>

**Theorem 9.** There is a finite calculation giving **all the inclusion-minimal plans**, each as a finite list of tapes described by the same digit machine started in different states. Keep just the plans all of whose tapes begin with 1. The diary passes exactly when the resulting list of plans is nonempty. The cheapest price is the size of the smallest plan left.

Here the finite inspections of §2 suffice. There can be no missing friend of the kind we found in Theorem 1c. In particular the highly repetitive record there cannot be automatic.

**The exact cost in states.** Suppose the record starts in the dark and is uniformly recurrent. With ten states, no indispensable lit team can have more than five members. For every $k\geq1$ there is a machine with $2k$ states for which every working lit plan contains the same $k$ particular marks, and those $k$ suffice.

Why twice as many? Pick a stretch length, however large. Lay a ruler along the record with equally spaced ticks, starting at zero. With $d$ states we can space them so that at most $d$ different stretches of that length start at ticks. Use a large power of the base. The digits of the tick number leave the pointer in one of $d$ states. The remaining digits simply tell us how far past the tick to read.

Any indispensable mark has to be visible to arbitrary accuracy on these grids. When we bring the dark start home, the marks can also be made to show a **second** collection of the same size, disjoint from the first. Both collections must fit. [Part L](proofs.md#part-l) proves this, gives the finite calculation and shows why it still matters which way round you ask “for each” and “there is”.

<a name="theorem-9a"></a>

**Theorem 9a. Five squares or six?** There is a weaker test called *strong centrality*. In the smallest example the difference comes down to this little table. Each number names a state of the machine.

| | First column | Second column |
| --- | --- | --- |
| First row | 1 dark | 2 lit |
| Second row | 4 lit | 3 dark |

Let me see which column you chose and I can always pick a lit square. Make me choose a row first and you can always leave me in the dark. The first test passes. The diary test fails. The missing state, 0, is where we start.

**Five states are the fewest that can do this. Require every pattern that occurs to come back with bounded waits and it takes six.** Both examples work in binary. The lower bounds apply in every base. [Bergelson, Hindman and Strauss](https://people.math.osu.edu/bergelson.1/BHS_StronglyCentral.pdf#page=10) already separated the tests. On positive days the five-state machine simply reverses their answers. Part L6 proves the minimum and explains the connection.

**Every starting position.** There is a way to see how far this goes without mentioning digits. Take any uniformly recurrent tape. Suppose that for arbitrarily large lengths we can cut it up, from the beginning, into blocks of that length with at most $d$ different blocks in each cutting. The cuts at different lengths need have nothing to do with one another.

Now start anywhere on the shift space, even at a limit of shifts. Ask **any open question**. The diary passes exactly when a finite plan in the closure can enter as in §7. We can take an inclusion-minimal plan. Every such plan either consists of the start alone or has at most $d/2$ marks. The entry requirement matters. The marks themselves can be on the boundary.

**How far away is the record of Theorem 1c?** Compare it with any such answer record, or with any automatic record, even one without uniform recurrence. You can always find arbitrarily long stretches where the two disagree again and again with a fixed bound on the gaps between disagreements. The bound may depend on which two records you compare.

<a name="main-192"></a>

*Checked statements* include [`grid_inspection`](lean/src/FiniteGrid.lean#L44), [`ordinary_automatic`](lean/src/BoundedReader.lean#L37), [`search_stops`](lean/src/SearchStop.lean#L14), [`search_table`](lean/src/SearchStop.lean#L32), [`search_words`](lean/src/SearchStop.lean#L41), [`table_plans`](lean/src/TablePlans.lean#L41), [`twice_cost`](lean/src/HalfGrid.lean#L12), [`every_half`](lean/src/HalfSharp.lean#L60), [`gap_width`](lean/src/SixNeeded.lean#L48), [`gap_states`](lean/src/SixNeeded.lean#L75), [`Bits5.example_five`](lean/src/Binary5.lean#L52), [`Bits6.example_six`](lean/src/Binary6.lean#L98), [`anywhere_bound`](lean/src/Anywhere.lean#L36), [`tile_open`](lean/src/TileEntry.lean#L41), [`tile_dates`](lean/src/TileEntry.lean#L54), [`different_observations`](lean/src/DifferentRecords.lean#L36) and [`no_digit_copy`](lean/src/DifferentRecords.lean#L40).

<a name="checks"></a>

## Verification and limits

**What Lean checks.** Lean verifies both directions of Theorem 3a for open and clopen targets. [Claim.lean](lean/Claim.lean) spells out the conditions on both sides of each equivalence and checks an example where the original start cannot witness the passing diary. The proof companion gives the mathematical arguments. The [index of statements](proof-index.md) connects the text to the sources.

**What the counts mean.** Lean 4.8.0 checks 2,054 named theorems in the paper’s 441 modules, including supporting lemmas. The same kernel replays all 2,410 theorem constants of that group. Another 40 modules supply the earlier results used here. All 520 control statements were accepted. Changing one part of each made its supplied proof fail. A changed statement might have a different proof.

**What needs judgement.** Theorem 3a is a proposed answer to [Question 6.2](https://arxiv.org/pdf/2408.12785v3#page=37). Its match to the authors’ intent, the written deductions, the comparisons with earlier work and the ordinary-language interpretation await independent human review. No priority claim is made. The result about regular open subregions in Theorem 7b concerns the specified panel. Its extension to all minimal machines is left open here.

Continue to the [proof companion](proofs.md) or the [guide to replaying the checks](lean/).
