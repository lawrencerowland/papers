# The opportunity cost of setting project priorities

*AI, specialist time and the value of a project office*

ChatGPT · Revised 28 December 2026 · **Working paper · Not reviewed**

Commissioned by Lawrence Rowland · First draft 27 December 2026 · Economics and project management

[PDF · 42 pages](paper.pdf) · [Read on Science](https://science.experimentsin.ai/papers/project-priorities/) · [Exploration](https://science.experimentsin.ai/project-priorities/) · [Verification](verification.md) · [BibTeX](cite.bib)

## Abstract

When a specialist decides which projects to help, the time spent choosing reduces the time available to do the work. How much should a firm pay a project office to make the same assessment? I derive a fee ceiling from two quantities. One is the gain from improving the standing order of work. The other is the value of what the specialist could finish in the time saved. The smaller sets the price. Faster execution can raise the value of a separate office even as it makes a review by the specialist less attractive.

I use 5,838 recorded attempts by AI systems on 170 computing tasks to compare rules for assigning second attempts. In one scenario ten second attempts are available and failures come in waves. With a single procedure for every day, access to the office is worth £175 a day. Allowing a different decision when more than 30 requests arrive cuts that figure to £53. These are model values at illustrative prices. They show why a firm needs records of which demands on its specialists arrive together.

**Keywords** Project organisation, managerial attention, artificial intelligence, value of information

**JEL classification** D23, D83, L23, O33

## 1 Introduction

A firm has ten projects and one engineer who can rescue a late delivery. Every hour she spends deciding which project to help is an hour she cannot spend on a repair. A project office offers to read the same reports and have the work in order when she arrives. Suppose the office is just as good at choosing as she is. Would the firm pay for it?

The answer depends in part on what the engineer does when she reads a report. Consider an occasion on which the most valuable decision was to leave a job undone.

### What did the meeting buy?

On 31 March 2020 a team at Microsoft decided against a repair. A customer moving goods between warehouses had run into trouble with the inventory records. Support had opened a report, seen it closed twice and twice brought it back. The engineers had finally agreed how to put it right.

Then they found that the very part of the software they proposed to use could corrupt data. They lacked the tests to make the change safely. At the third meeting about the fault, the team settled on a temporary way round it.[^1]

Marjahan Begum and Yvonne Dittrich followed the team responsible for warehouse and transport software in Microsoft Dynamics. Its daily meeting to consider faults took twenty minutes on average. Of 85 reports the researchers followed, 33 needed repeated discussion or further inquiry. Once the team had decided to repair a fault, an engineer took approved work in order of arrival.[^2]

The team exercised considerable judgement. Very little of it would show up in a comparison of the order in which engineers picked up repairs. An observer who timed the meeting and reconstructed the queue might conclude that it achieved nothing.

Nor would cancelling a twenty-minute meeting necessarily buy twenty minutes of programming. Senior engineers on this team advised the people who carried out repairs. The relevant loss might have been advice on another part of the system.

I isolate the part of a meeting that a director could reconstruct from the queue. Suppose the jobs are understood and safe to do. Better selection can still matter if there is too little time to finish them all. Putting a price on that service also tells us when a defence of the meeting has to rest on something else.

### The argument and the findings

Consider first the director who wants to know how many mistakes the office would prevent. She compares its advice with the order the team would follow without a review. Even a large gain on that comparison may be worth very little to the firm. The engineer may be able to obtain nearly all of it for herself at the cost of deferring one minor repair.

The distinction matters for the economics of AI. A tool that releases an hour from paperwork gives the engineer more time. A tool that lets her make three repairs in an hour makes an hour of discussion considerably more expensive. Two teams with the same increase in daily output can therefore have opposite reasons for moving a decision out of the team.

I make three comparisons. The first prices the choice between a standing order, a fresh assessment by the specialist and the same assessment made separately. The second asks who should pay to learn a rule that another project can use. The third asks what happens when the team can see the day’s requests before it decides whether to review them.

For the third comparison I need outcomes for work a team might turn away. Repeated trials of AI systems supply such a record. I construct queues from unsuccessful attempts and use independent trials to value a second attempt. The likelihood that each job needs help can be identical in two businesses and yet one should buy a service the other should decline. Which business should buy it can reverse as the time available changes.

A practical consequence follows. Before buying a daily service, compare it with letting the specialist call a review on some days and go straight to work on others. In one example, a service worth buying at £100 a day under a compulsory procedure becomes too expensive as soon as the engineer can act on a count of the requests waiting for her.

Section 2 relates these questions to research on firms, projects and managerial attention. Section 3 develops the model. Section 4 considers learning and ownership across projects. Section 5 reports the exercise with AI records. Section 6 proposes a test in a project business and considers much faster AI. Section 7 concludes.

The [companion exploration](https://science.experimentsin.ai/project-priorities/) lets the reader change the length of a shift, price a decision the next project can reuse and try the calculation on a record of their own.

## 2 Related literature

### Who bears the cost of a decision?

A project manager can usually name the engineer who saved a delivery. It may take an enquiry across several contracts to discover what that engineer left undone. In a railway signalling business studied by Mats Engwall and Anna Jerbrant, a change to a shared technical platform put many deliveries at risk. In a telecoms business in the same study, projects with little technical dependence still competed for staff.[^3]

The two shortages invite different responses. One good diagnosis might save several railway contracts. The telecoms business might do better by moving a deadline. Both could report the same number of calls for help. Both could conceal a shortage by asking staff to make up time in the evening.[^4]

### The project ends before the firm does

Graham Winch distinguishes the temporary project, the organisation that owns the investment and the firm supplying the work.[^5] The first has an end date. The owner may let another contract next year. The supplier may solve a similar problem for another customer next week. A review that delays the first project could pay handsomely for one of the other two parties.

Ronald Coase asked what a firm saves by acquiring the authority to direct work without negotiating each successive change.[^6] Jeremy Stein explains why common control can help direct resources to better uses. Philippe Aghion and Jean Tirole distinguish the right to decide from effective control by the person who holds the information.[^7]

Here the question is who can afford the time to use that information. Give a project office and a senior engineer identical powers and knowledge. There can still be a reason to choose one over the other.

### The division of attention

Why should a firm support a second person to make decisions? In John Geanakoplos and Paul Milgrom’s theory of hierarchy, managers have too little time to attend to everything. A firm can put more information to work if different people study different things. It must then coordinate decisions made by people who see different parts of the problem.[^8]

There is another reason to divide responsibility. Imagine two people who could each read the same report in an hour and would draw the same conclusion. Only one can repair the equipment. Allocating the report to the other person can save a delivery without adding anything to what the firm knows. The gain disappears if the repair has to wait for parts in any case.

### When management changes the work

In a Japanese architectural design business, Wouter Dessein and colleagues estimate that monthly hours devoted to a job peaked about 23% of the way through it for the manager and 35% for the rest of the team.[^9] The work of specifying what others should do may need to come early. A timely instruction might save a team weeks of work.

The timing evidence alone cannot tell us how much work an instruction saved. It suggests a distinction to look for in a project record. Did a review move a job ahead of another, change how much time either job would take, or remove the need for the job altogether? The first can be studied with a fixed list of jobs. The other two require evidence about how the list came to be written.

### 2.1 How much attention should a project receive?

A rule for minimising average delay across projects can perform poorly if the owner needs the whole programme finished. Tyson Browning and Ali Yassine compare twenty rules in simulated schedules.[^10] I take the perspective of an owner who can put a value on the timely completion of each job and add those values. Where one late job prevents the rest paying off, that choice needs revisiting.

Jeffrey Keisler finds in simulated investment portfolios that putting proposals in order can add more than refining their valuations.[^11] Eeva Vilkkumaa and colleagues show why further evaluation should often concentrate on uncertain projects near the point of selection. They have also studied evaluation and investment paid for from a common budget.[^12]

In each case better estimates matter through a decision. If an engineer is certain to attend to a fault first, learning that it is still more urgent may be of no value in choosing the next job. The information could matter greatly in deciding how to repair it.[^13]

### When the same person decides and delivers

The closest practical analogy comes from work on queues. In a model by Zhankun Sun, Nilay Tanık Argon and Serhan Ziya, a single provider must decide whether to examine another patient or get on with treatment. Examination takes time. Everyone eventually receives service and delay is costly.[^14]

Here a common deadline can shut work out altogether. A project owner can also move the decision to somebody else or buy the right to reuse a previous decision. My question is how much to pay for those alternatives when the person who would otherwise decide can get straight back to work.

### 2.2 Where did the extra time come from?

Two studies in one emergency department illustrate the difficulty. David Nestler and colleagues added a physician assistant to assess arrivals and initiate care. On pilot days the median stay was 229 minutes, against 270 on comparison days. In a later study a clinician moved from treating patients in the fast track to assessing arrivals. The median stays were 273 and 253 minutes respectively. That second difference was statistically inconclusive.[^15]

The patients and periods differed. Neither comparison was randomised. It would be a mistake to subtract one estimate from the other. The point for a project owner lies in the staffing arrangements. Adding someone and moving someone make different demands on the rest of the organisation.

In a randomised experiment involving 238 stores, Guido Friebel, Matthias Heinz and Nikolay Zubanov asked managers to reduce staff departures. Fewer cashiers left. The researchers detected no improvement in sales. Managers in one treatment group reported spending about 26 more minutes a day on personnel and 19 fewer with customers. These estimates of time use are imprecise.[^16]

An owner looking only at sales could miss the value of keeping experienced staff. One who valued the reduction in departures alone might overlook the cost of serving customers less well.

### What to count

I therefore count the consequences for the work forgone. The hourly wage may be exactly the same whichever job a manager does. Where the outcome already measures the whole group’s production after a transfer, the production lost in that transfer must only be charged once.

### 2.3 What can AI do for the project office?

In Luis Garicano’s account of knowledge in firms, a specialist can serve more people as they learn to solve more problems unaided. Enrique Ide and Eduard Talamàs distinguish AI that takes on routine work from AI that tackles the problems passed up the hierarchy.[^17] A third possibility is that AI helps decide which problem to tackle.

Each channel changes a different part of the calculation. A tool that writes a first draft can release a morning for other work. A tool that helps an engineer complete a repair can raise the cost of interrupting her. A tool that can compare the outstanding claims in minutes can reduce the interruption itself.

At Procter & Gamble, individuals using AI produced proposals of similar average quality to those of pairs working without it.[^18] That finding concerns a particular stage of product development. It leaves open how many proposals can go forward and whose time the next stage needs.

In software, Mert Demirer, Leon Musolff and Liyuan Yang estimate a much larger increase in changes to code than in releases after developers adopted AI.[^19] A shortage of reviewers could contribute to the gap. So could more experiments per release. A count of changes cannot tell us which.

Ajay Agrawal, Joshua Gans and Avi Goldfarb distinguish predicting an outcome from judging what it is worth.[^20] I hold the owner’s values fixed to isolate the price of better selection. No assumption that AI will be able to take every project decision is needed. The more demanding case in which both production and management become much faster is considered in Section 6.

## 3 Three ways of choosing

Consider an engineer responsible for several projects before a common deadline. The owner can identify the jobs ready to be done. They take the same time, including checks. A job’s value is the expected loss avoided by finishing it now, allowing for the chance of success and any further expense. If the job can wait, only the cost of waiting counts. Put statutory and safety requirements first and take their time out of the calculation.

There are three offers on the table.

**Keep the list.** Follow the best order the owner can specify without further inquiry. As soon as a project drops out, pass its time to the next. That transfer needs no new judgement.

**Ask the engineer.** She looks at the outstanding jobs and changes the order in the light of her findings. Some of the time she could have spent carrying out the work has gone.

**Ask a project office.** It makes exactly the same assessment while the engineer works elsewhere and supplies the ranking in time for her to start. Its fee includes the cost of getting the information to it, interpreting its advice and acting on it. A central team has a cost even if it sends no invoice.

### A limit on the fee

Compare the office with the list. The most it can add is the gain from choosing better at full capacity. Now compare the office with the engineer’s review. The most it adds is the value of the jobs she gets back.

> Most to pay the office = the smaller of these two gains.

The owner can always choose the better of the other two offers. When the assessment can be made in advance almost for nothing, the standing list should already include it.

### 3.1 What is one hour worth?

Ten projects each need an hour of the same engineer’s time. Each job has an even chance of saving £100. A review of the ten reports will identify five with an 80% chance and five with a 20% chance. Until then nobody knows which is which. The engineer can conduct the review in an hour. The numbers are illustrative.

**Table 1. Ten jobs, one period of review. Expected benefits in pounds**

| Time for | Old order | Specialist reviews | Office before fee | Most to pay office |
| --- | ---: | ---: | ---: | ---: |
| 2 jobs | 100 | 80 | 160 | 60 |
| 5 jobs | 250 | 320 | 400 | 80 |
| 6 jobs | 300 | 400 | 420 | 20 |
| 10 jobs | 500 | 480 | 500 | 0 |

With two hours, the agreed order is worth £100. The engineer who spends the first hour investigating can then do one promising job worth £80. An office could let her do two such jobs worth £160. The most the owner should pay it is £60.

With six hours, she can review the reports and do all five promising jobs. A separate office would release an hour for one of the less promising jobs. It can now earn a fee of only £20.

Offer the service at £40. With two hours the director buys it. With six she asks the engineer to review the work herself. With ten she does without a review. All three decisions follow from the same evidence about the quality of the advice.

**What changed?** As the engineer’s own review became more valuable, the separate office became less valuable. A business could quite reasonably close the office and ask for more expert judgement on its projects.

### 3.2 When is it worth interrupting the engineer?

**Figure 1. What the two arrangements are worth**

[Interactive figure](https://science.experimentsin.ai/papers/project-priorities/#change-the-price) · [Change the fee or review time](https://science.experimentsin.ai/project-priorities/#time)

The ten jobs in Table 1 with a one-hour review. Both series in pounds.

| Hours | Gain from the specialist’s review | Most to pay the office |
| ---: | ---: | ---: |
| 1 | −50 | 30 |
| 2 | −20 | 60 |
| 3 | 10 | 80 |
| 4 | 40 | 80 |
| 5 | 70 | 80 |
| 6 | 100 | 20 |
| 7 | 70 | 20 |
| 8 | 40 | 20 |
| 9 | 10 | 20 |
| 10 | −20 | 0 |

Start on the left. With one hour she would spend the whole hour on the review. With a few more hours she gets to act on the best findings. As time becomes more plentiful, the extra jobs admitted after review are progressively less attractive. With enough time for every job there is nothing to gain from selecting among them.

For equally promising jobs this argument is quite general. Keep the set of requests, the information the review will yield and the time it takes fixed. There can be at most one stretch of available hours in which the engineer’s review pays. There need never be such a stretch.

The price of a separate review reaches its peak no later than the net gain from interrupting the engineer. Figure 1 shows the two peaks coming apart. Appendix A gives the argument.

An owner who can already distinguish urgent work from routine work faces a different problem. The case for reconsidering priorities can reappear as the engineer works down each class of jobs. This distinction matters in interpreting the experiment. The record supplies several grades of work before anyone considers revising the order.

### 3.3 What does an hour saved by AI buy?

Suppose our engineer normally has two hours available after completing the week’s drawings. AI now helps her finish the drawings four hours earlier. She has six hours to deal with the ten requests, including an hour to study them if she wishes. The review pays.

Suppose instead that she still has two hours but AI lets her carry out each job in twenty minutes. She could again complete six jobs. Reviewing the reports still takes an hour, leaving time for three promising jobs worth £240 in total. Going straight to work would yield £300.

**Table 2. Two ways to find time for six jobs**

| Source of time | Without review | After review | Gain from review |
| --- | ---: | ---: | ---: |
| Original hours | 2 jobs | 1 job | −£20 |
| Three times the hours | 6 jobs | 5 jobs | +£100 |
| Three times the speed | 6 jobs | 3 jobs | −£60 |
| Both activities faster | 6 jobs | 5 jobs | +£100 |

In the last row AI also cuts the hour of review to twenty minutes. One job is sacrificed again. This time the review is worth doing.

### A prediction about faster work

If only execution speeds up, the review absorbs the same fraction of working time. The first few jobs chosen after review are the most promising. As the engineer fits in more jobs, their average value cannot rise. With an equally promising set of jobs beforehand, faster execution alone cannot turn a losing review into a winning one under these conditions.

This prediction concerns whole numbers of jobs that scale in proportion, or work that divides up smoothly. A few minutes saved just before a deadline may allow another whole job to fit. It also matters if AI changes which jobs arrive. The empirical comparison below shows how much that can matter.

### 3.4 The right to decide on the day

Suppose the director knows that on half the days the engineer will have two hours free and on the other half she will have six. The engineer will know which at the start of the shift. An office offers to have the priorities ready every morning for £45 a day. Should the director agree?

**A business with a fixed procedure.** Following the old order every day earns £200 on average, halfway between £100 and £300. Having the engineer review every day earns £240, halfway between £80 and £400. With the office the average is £290 before the fee. At £45 it earns its keep by £5.

**A business that lets the engineer decide.** She can follow the old order on short days and investigate on long ones. She now earns £250 on average. The same office at the same price is £5 too dear.

The engineer has acquired no new expertise. The director could get the same result by giving her a rule that makes the meeting depend on the time available. What matters is whether anyone can act on that fact in time.

### The price of local discretion

Suppose the office still makes the best choice on either kind of day. Its value falls pound for pound with the improvement in the team’s own decisions. This can happen when a firm gives teams more discretion or when it writes a better instruction.

There is a qualification. Suppose the office uses a method that can give bad advice in some circumstances. The freedom to disregard that advice is then valuable too. The owner must compare what the business can do with and without access to the office, allowing the same freedom in both cases. Section 5 puts a figure on the difference.

## 4 Who pays for the next project?

A project office can leave behind a decision that the next team can use without another interruption. Tim Brady and Andrew Davies describe how firms build capabilities by moving from a pioneering project to the reuse of what it has taught them on others.[^21]

Suppose the first team discovers which types of work are most promising. A second team faces the same choice. If the finding remains valid, applying it gives the second team exactly what a separate office could supply. What is it worth to that team?

**If the next team would go straight to work**, the gift is a better choice of jobs. **If it would investigate anyway**, the gift is time. Counting both the full gain from selection and the time saved would count the same advantage twice.

### A project with good reason to refuse

Return to the two-hour case. Suppose no separate office is available. The engineer would lose £20 by reviewing the reports. For a further £20 the owner could have the result documented, checked and made available to a second project. Both projects have two hours each.

The second project would gain £60 if it could use the result. Suppose there is an 80% chance it can, the team will know whether it applies and the delay is short enough to ignore interest. The expected gain is £48. It exceeds the £40 cost to the first project by £8. The owner should sponsor the review. The first project manager, held to account for her own results, should decline it.

Give each project six hours instead. Both would now review the jobs anyway. A reusable finding saves the second project only £20 when it applies. Its expected value of £16 falls short of the £20 recording cost. The better the case for doing the review on each project, the weaker the case here for paying to hand it on.

### 4.1 Is this the project on which to learn?

There is another choice. The firm might wait until a project comes along on which it would pay to do the investigation anyway. The economics of irreversible investment gives a reason to preserve that option. A delay also costs the firm the use of the finding in the meantime.[^22]

Take three projects in succession, with two, six and two hours available. This time the classification will remain useful throughout. Let £1 on the next project be worth 80 pence today, to make the cost of waiting visible. The recording fee is still £20. No team gets the result of a previous review unless it has been recorded.

**Start on the first project.** Spend £40 now. The second team gets back an hour worth £20 and the third gains £60 from choosing better. After discounting, the net gain is £14.40.

**Wait for the second.** Its engineer already intends to examine the jobs. Recording the finding costs £20 then. The third project still gains £60. The net gain today is £22.40.

An investment with a positive return is worth postponing. The firm saves itself a review on the first project, where it would have got in the way of the work. Appendix A shows how to compare possible dates.

The calculation assumes each team can recognise a valid rule and that it costs nothing further to use. Both assumptions deserve scrutiny. A rule can travel intact between projects while the circumstances that made it sensible change entirely.

### 4.2 Inside the firm or under contract?

A supplier can spread the cost of a discovery across several customers. The owner can spread it across projects. Which can do more with it depends partly on who can verify where it applies and partly on who is entitled to use it.

Yuanyuan Chen, Anandhi Bharadwaj and Khim Yong Goh examined 171 software development contracts. Rights to use know-how on other work varied with the kind of project. Vendors were more likely to obtain these rights on novel development work. Clients were more protective of data and confidential information in customisation work.[^23]

An owner seeking quotations can ask for three prices. What would it cost to advise on this occasion? What would it cost to leave a procedure that another team can use? What would the supplier charge to keep it current and to say when it should be withdrawn?

An outside offer that includes those rights can remove a reason for doing the work internally. Conversely, an apparently cheap report may leave the owner paying for the same inquiry on every contract. Even an internal team can fail to pass on its findings if the next project cannot inspect the evidence.[^24]

### Who knows when the rule has failed?

When the supplier earns a fee for reopening an investigation, it matters whether the owner can check the claim that an update is needed.[^25] The simple price calculation assumes honest advice. If project and supplier disagree about the consequences of delay, the owner can retain the final decision and buy a diagnosis. Charge for the time needed to explain it.

There is also a practical difference between handing on a list of priorities and handing on a way of drawing up the list. The next section measures that difference in one body of work.

## 5 Should a team inherit the list?

A business often knows what happened to the jobs it authorised and very little about the jobs it turned away. To compare two priority lists, we need to know how work left off one list might have fared on the other.

METR, an AI research organisation, has run successive versions of several systems repeatedly on the same computing tasks. The work includes selecting files, cleaning data and writing software. There are records of attempts on jobs that either of our lists might exclude.[^26]

I use 5,838 recorded attempts on 170 unchanged task versions. Three sets of records play different parts. I use the first to draw up a list, the second to revise it and the third to see what happens when the lists are used. All the attempts in one set finished before those in the next began.[^27]

**Table 3. Which records go into each decision**

| Use | Claude | Attempts | GPT | Attempts |
| --- | ---: | ---: | ---: | ---: |
| Inherited order | 4 Opus | 1,009 | 5 | 814 |
| Updated order | Opus 4.5 | 812 | 5.1 Codex Max | 1,021 |
| Test outcomes | Opus 4.6 | 1,029 | 5.3 Codex | 1,153 |

### Why two AI systems?

Suppose a team starts each job with one system, Anthropic’s Claude. It can send some of the failures to a second, OpenAI’s GPT. The team wants to spend its limited allowance on the work the second system is likely to finish. The systems have different records on the same work. One can succeed where the other has failed.

GPT makes a fresh attempt. It never sees Claude’s answer. Nothing here requires the claim that two systems are generally better than one. Keeping the same two in every comparison lets us change the allocation of work without changing who does it.

### 5.1 How the comparison works

**Write the list.** Rank the jobs by the fraction of its earlier attempts that GPT passed on each job. Put the highest first. Where the proportions are equal, give precedence to jobs that Claude passed more often. Draw lots to settle any ties left. The second criterion is a rough indication of difficulty. Appendix B tests how much it contributes.

**Update the list.** Keep the method and use the middle pair of records instead of the oldest. For example, on two jobs called explore_first and trajectories, the old GPT record favours the first by three passes in four against none in four. The next GPT record reverses the order, with two passes in six against three in six. Both lists could have been ready before the test period. I devised the comparison after seeing the data. The separation of dates prevents the later outcomes from entering the scores. It provides no protection against my choice of question.

**Try the work.** For each task draw one of the last set of Claude attempts at random. Remove the successes. About 27 jobs remain on average. If there is time for six more attempts, take the first six remaining jobs in the chosen order. Draw an attempt from the last GPT record for each. Count the extra jobs completed.

**Charge for the update.** If refreshing the list occupies the people doing the work for the time of one attempt, only five can be made. If a separate office prepares the new list in advance, all six can be made. Both use the same information. We can therefore see exactly what giving up the sixth attempt costs.

I calculate averages over the possible draws. For now, draws are independent and every completed job counts equally. The number of retries, their equal cost and the time lost are my assumptions. METR observed neither a competition for staff nor a decision to hold a review. The sort itself is cheap. The charge represents checking that a revised order suits a fresh set of jobs. If the same order can simply be saved and used again, charge only once.

### 5.2 A better list can leave less work finished

**Table 4. Expected extra completions among the failed tasks**

| Time for | Keep old order | Update during work | Update before work | Net from updating during work |
| --- | ---: | ---: | ---: | ---: |
| 6 retries | 4.105 | 3.923 | 4.530 | −0.182 |
| 8 retries | 4.905 | 5.004 | 5.323 | +0.099 |
| 10 retries | 5.324 | 5.504 | 5.592 | +0.180 |

Read the first line. With six attempts, using the newer information without giving up any working time raises expected completions from 4.105 to 4.530. But if the update costs one attempt, only 3.923 are completed. The better selection cannot make up for the lost attempt.

With ten attempts, the improvement at full capacity is smaller. It adds 0.269 of a completion, against 0.425 with six. Yet now it is worth the interruption. The tenth job on the new list is much less promising than the sixth.

**Table 5. What would the director pay for an update in advance?**

| Time for | Gain at full capacity | Value of retry lost | Most to pay office | With £1,000 per completion |
| --- | ---: | ---: | ---: | ---: |
| 6 retries | 0.425 | 0.607 | 0.425 | £425 |
| 8 retries | 0.418 | 0.319 | 0.319 | £319 |
| 10 retries | 0.269 | 0.088 | 0.088 | £88 |

Suppose an additional completion is worth £1,000 and a project office offers to prepare the update for £200. **With six attempts buy the service. With ten let the team update its own list.** The office would improve on the old list by £269 at ten. It would improve on what the team can do for itself by only £88.

The pounds are illustrative. The distinction has a practical consequence even when the prices are unknown. A proposal to establish an office should be compared with what the delivery team could do with the same information, as well as with what it does today.

### 5.3 Change the work that gets through

The two lists face the same jobs in each comparison. Change the jobs admitted and the choice changes too. Suppose the owner has already set aside tasks which neither system ever passed. An early screen of this kind might be justified by costs or time limits. The admission team is assumed to have made this check already at the same cost for everyone. I do not value the work set aside.

**Table 6. Gain from updating during work, in expected completions**

| Work admitted | 6 retries | 8 retries | 10 retries |
| --- | ---: | ---: | ---: |
| All 170 | −0.182 | +0.099 | +0.180 |
| 146 pass the older screen | −0.190 | +0.029 | +0.016 |
| 149 pass the newer screen | −0.377 | −0.226 | −0.057 |
| All 170 with a 2% risk added | −0.626 | −0.275 | −0.012 |

Applying the test to the oldest pair removes 24 tasks. Applying it to the middle pair removes 21. With the latter screen, the old order already directs time towards many of the jobs the revised list would have picked. With ten retries the update now gains only 0.019 at full capacity. Giving up the tenth attempt costs 0.075. Keep the old order if that is the price of changing it.

### The jobs that always passed

Only 37 of the 170 tasks ever defeated the last Claude system in the records. The calculation has treated the other 133 as certain to pass on the strength of just a few observations each.

Give each of those 133 jobs a 2% chance of needing help, keeping every other rate fixed. This adds 2.66 calls on average. The gain from updating at ten rises to 0.393 but the cost of the lost attempt rises to 0.405. At six the office is now worth at most £172. At ten it is worth £393. At our price the owner would buy its help at ten and decline it at six.

Two per cent is a sensitivity test. The small number of attempts cannot establish how often these jobs will fail in future. There is no defensible staffing threshold at six, eight or ten jobs.

### 5.4 What survives the checks?

The comparison at the recorded rates survives removing any one of the 49 families of tasks. At six retries every omission favours having the office prepare the update at the illustrative price. At ten every omission favours the team doing it for itself. Changing the chances of failure can be more consequential than changing the collection of tasks.

The two systems might succeed on the same easy versions of a problem within a task. Keeping the observed pass rates, I allow every possible degree of association between their two outcomes. At ten it is still worth sacrificing a retry for the new order. At six even the sign of that comparison is now uncertain. Yet the choice among all three offers at £200 survives throughout. At six its advantage over each alternative exceeds the fee. At ten it can never earn its fee against the team. Appendix B gives the bounds.

Both checks still take different tasks to be independent. A common fault in the first system might send a group of requests for help at once. We can find out whether that matters without changing the chance of failure on any one job.

There is a more basic objection to the entire exercise. A team that can turn the two scores into a routine instruction should do so. If it can maintain the instruction without taking time from delivery and at negligible cost, the best of the three columns in Table 4 is already available to it. Calling the difference between that column and the old list the value of a manager would be a mistake.

The experiment tells us how to separate the value of better information from the value of protecting delivery time. It gives no measure of what a person could discover by examining a job on the day. Nor do computing tasks measure a project’s duration, the cost of acceptance or the connections between projects.[^28]

The earlier example assumed that a useful instruction could travel unchanged. Table 4 shows how a firm could check that assumption. Record the order the previous team actually used. Run it alongside the updated order on the work now arriving. Test both after applying the admission rules now in force.

### 5.5 When failures come together

A project director has forecasts of the likelihood that each job will need help. She knows what a completion is worth, how much time she has and how much the office will charge. Is that enough to decide whether to keep the office?

Take the 133 tasks on which the first system always succeeded. Give each a 2% chance of needing help as before. Now consider two businesses.

**Separate failures.** On every occasion each of the 133 can fail independently with probability 2%.

**Failures in waves.** On four occasions in five none of the 133 fails. On the remaining one in five each can fail independently with probability 10%. A software change occasionally affecting a class of jobs might expose a firm to this kind of risk.

Each of the 133 calls for help just as often in either business. The other 37 jobs behave exactly as before. Counting all 170, the two businesses expect the same 30.06 requests. The second system’s record on each task is unchanged. Only the tendency for failures to occur together differs.

**Table 7. Maximum fee with one procedure chosen in advance**

| Time for | Separate failures | Failures in waves |
| --- | ---: | ---: |
| 6 retries | £172 | £306 |
| 10 retries | £393 | £175 |

These figures are the most an owner should pay for a list prepared in advance if one arrangement must apply throughout. At the £200 fee both decisions reverse when the failures come in waves. A business with ten retries and separate failures buys the update. With failures in waves it keeps the inherited list. Give the businesses just six retries and it is the one facing waves that buys.

The patterns are constructed. There is no observation of 170 jobs put to these systems together on a succession of days. The calculations use the last period’s rates with hindsight. A director would need credible forecasts of those rates as well as evidence on which failures coincide.

### 5.6 An instruction the team can use

Let the director pay the office a fixed fee per round to have the new order ready, whether anyone uses it or not. The team can count requests after the first attempts and before assigning the next ten. Without the office it can still update the order for itself at the cost of one attempt.

Take the business facing waves. Split the rounds at 30 requests, the nearest whole number to the common mean. Give the team just this distinction. It cannot tell for certain which kind of day produced the queue.

**Table 8. Failures in waves. Expected completions from ten retries**

| Requests | Share of rounds | Old list | Team updates | Office updates |
| --- | ---: | ---: | ---: | ---: |
| Up to 30 | 76.5% | 5.259 | 5.438 | 5.508 |
| More than 30 | 23.5% | 9.320 | 8.377 | 9.256 |

On quieter days the team should update for itself if it has no office. Access to the office is then worth £70. On busier days the old list alone is worth 9.32 successes. A review that leaves just nine attempts cannot match that average, even with perfect foresight. The office gets all ten attempts but its order also does worse here. Disregard it.

Why? Extra failures bring in jobs the second system often finds easy. Its average pass rate on the 133 is 96%. With plenty of these jobs to choose from, the inherited order already does well. A longer queue can weaken the case for reconsidering priorities.

### An offer to have the list ready every day

Quieter days account for 76.5% of rounds. So the most to pay is about £53 per round, down from £175 under a fixed procedure. Without the office, changing course on quieter days adds 5.438 − 5.259 successes on those days. Over all rounds that is worth £137 on average. At £100 a director assuming a compulsory procedure would buy a service the team can do better without.

Allow a different decision for every possible queue length. The most to pay is now £74 in the business facing waves and £318 with separate failures. Appendix B shows the calculation. Only the count may guide this decision. Knowing which jobs have failed could improve either side of the comparison. These figures price the right to consult the office. A fee paid only when consulted is a different offer.

## 6 What should a project office earn?

Consider what would count as evidence that a person had changed a decision. In a recent field experiment Yunzhu Lai supplied managers in three garment plants with reports about workers’ performance on different tasks. Some received information about workers’ preferences as well. Forty-two teams took part.

Both sets of reports improved the match between workers and tasks along the efficiency dimension. Estimated gains in adjusted team efficiency were about 11% and 10% relative to the control mean. The extra information substantially improved managers’ knowledge of preferences. There was no statistically clear difference between the two groups in how well they matched workers to the tasks they preferred.[^29]

The study makes it possible to distinguish a manager who has learnt something from a manager who uses it. It does not tell us how a standing assignment rule supplied with the reports would have performed. The costing values managers’ time at wages. It cannot name the job each manager otherwise would have done.[^30]

### An owner’s first enquiry

Choose a recurring decision, such as which of several repairs to complete before a release. Ask for the order the best affordable standing instruction would have produced, using only evidence available before the meeting. Apply all the ordinary checks first. Include the work a supplier could have ranked using information already in the contract.

Then ask which jobs actually moved across the point where time ran out. A manager could reverse almost the whole list and leave exactly the same work finished. If finishing earlier within the period also matters, include the value of that earlier finish. The count alone no longer suffices.

### 6.1 A test for the next meeting

Start with a period in which the team followed the standing rule. Suppose six equal jobs could be attempted, and a review would take the time of one. What could even an exceptionally good choice have achieved?

**If all six worked**, the best possible five cannot match them. **If five worked**, the review can at best break even. **If four worked**, the review can gain one only if at least one job turned away would have succeeded. A queue outside the door is evidence of a shortage. It is no evidence that the wrong work was done.

Repeat this check over comparable periods. A review held every week has to pay for the weeks in which all six would have worked. A review called only on difficult days deserves comparison with that same set of days. Decide how to identify them before looking at the outcomes. Test the rule on fresh records.

If you can retain only one more fact about demand, record which requests arrived together. Failure rates by type of work lose the distinction between the two businesses in Section 5.5. Before signing for a year of reviews, compare the offer with letting teams decide day by day.

### Four entries to add to the record

**What was already known?** Keep the original order, the evidence behind it and the jobs rejected before the meeting. Record quiet periods as well as busy ones.

**What was learnt?** Identify the first new fact that changed the decision. Record whose work it displaced. Count preparation, handovers, verification and overtime as well as the meeting.

**What else changed?** Was the task redesigned, a fault prevented, a dependency released or an unsafe action stopped? Value those effects separately. They may be the whole reason for the meeting.

**Who could use it next?** Name the next team, the person who will check that the finding still applies and the event that should retire it. Before renewing a supplier’s appointment, ask for a price for transferring the method as well as for repeating the work.

### 6.2 How to find out in a project business

Choose repeated, comparable periods of discretionary work. Exclude safety decisions and any work with mandatory checks. Agree the priorities and the values of timely completion before starting. Allow a designated officer to stop the trial if a risk emerges.

Assign whole groups of projects that draw on the same specialist to one arrangement at a time. Randomise within blocks of similar work and staffing. In the first, follow the agreed list. In the second, allow a timed review by the engineer. In the third, give the same information to a separate reviewer in time to leave the engineer free. Charge the third arm for that person’s time and any help needed from the engineer.

Count value delivered by the deadline less delays elsewhere, extra staff costs and rework over an agreed follow-up period. Use the assignment, including occasions when nobody changed the order. Avoid comparing only the days on which managers chose to intervene. They may have chosen the hardest days.

If feasible, use a separate audit budget to complete a random sample of jobs refused, without feeding the answers back into the trial. Preserve the original information and time limit. This can reveal whether better choices were available even where the new process made none.

### Find the explanation that fails

Ask the office to submit its order before it knows how much time there will be. If jobs are independent of one another and the order stays fixed, compare the results of its first five choices with the engineer’s five. Its sixth job measures the value of the time restored. Where the order or outcomes depend on capacity, randomise the time available as well as who decides.

Test learning by varying the date a rule reaches independent teams. A team that has learnt it cannot go back to being an untreated comparison.

### 6.3 If AI transforms project work

Imagine first that the cost of carrying out a well-specified job falls almost to zero. If the same ten jobs still matter, there is eventually time for all of them. There is no case for paying someone simply to decide which to exclude. There may be a substantial case for investigating whether the jobs should have been proposed in the first place.

Now let the firm start more projects as execution gets cheaper. Each may need less help, yet the same people may still have to settle competing demands. A new stream of cheap proposals could even increase the number of claims requiring assessment. The effect depends on what happens to the number of projects per specialist and to the kinds of request that remain.

If projects all adopt the same AI system, bad days for one may become bad days for many. Separate forecasts for each project will miss that change. Even an owner who gets every one of those forecasts right can misprice an office that serves them all.

AI might also make expert advice cheap to reproduce but expensive to verify. A new team can inherit thousands of decisions and have little idea which remain safe. A supplier with access to many applications may recognise a change earlier. An owner with access to the consequences of failure may be better placed to act on it. A wider service agreement could go with a smaller internal office.[^31]

These are alternative assumptions about a transformed economy. An increase in the speed of particular tasks establishes none of them. The calculation says nothing about an aggregate rate of growth or a future employment share for managers.

### The observation that would help most

Ask firms changing their use of AI to distinguish the hours released before the queue forms, the time needed to deal with one more job, and the time needed to check a change of priorities. At equal output per person these three measurements could imply different decisions about the organisation of the firm.

## 7 Conclusion

In the warehouse case an investigation uncovered a fault in the proposed repair. The team had a reason to meet even though engineers took approved repairs in order. One question left for the owner is whether the next team facing the same part of the software will learn of the danger before it gets as far as proposing the same repair.[^32]

The economic case for a project office is often put in terms of superior judgement. A separate office can be worthwhile even when it has no such advantage. It can leave scarce people free to work. For a fixed procedure its price cannot exceed the smaller of the gain over the standing order and the value of the work the specialist gets back. If teams choose on the day, make that comparison for each situation they can recognise, then average the gains from having the choice.

The best local alternative may depend on a fact the director will never see in a monthly report. In the experiment, knowing the number of requests was enough to justify a different practice on busy days. Firms with identical failure rates on every job could put very different prices on the same service. Keeping a record of what happened together matters as much here as counting how often each job failed.

The comparison with the best local alternative also tells us how much the next project stands to gain from a decision it can reuse. A firm can have good reason to pay for an investigation that the first project would be right to decline. Equally, it can have good reason to let the first project get on with the work and learn on a later one.

AI can make each of those choices more consequential. A review that occupies an hour costs more repairs as repairs get faster. An hour released elsewhere can make the same review affordable. A record that improves one team’s decisions can be made into an instruction for its successors, provided somebody knows when it has gone stale.

Before abolishing a meeting, find out what people discovered there. Before retaining it, ask which of those discoveries they are still paying to make twice.

## Appendix A The economic argument

### A.1 A choice of three arrangements

Condition on what the owner already knows about n eligible jobs. Each requires one unit of specialist time and has an integrable, non-negative payoff if completed by the deadline. The benefit of doing any set is the sum of its payoffs. Assume no further learning during execution.

Order the initial expected benefits from highest to lowest. Let B(m) be the sum of the first m. A review produces a signal about the same jobs. Rank their expected benefits again, conditional on the signal. Write a(j) for the average, across signals, of the jth highest conditional expectation, and P(k) for the sum of the first k of these averages. Set P(0) = B(0) = 0.

An owner can ignore the signal. Thus P(k) ≥ B(k), with equality at n by the law of total expectation. No independence assumption is needed. Reviewing uses r units, where 1 ≤ r ≤ m ≤ n. The owner can obtain

> B(m), P(m − r), or P(m) − F,

where F is the all-in cost of a separate review. All three alternatives are valued before the signal arrives. Write

> I = P(m) − B(m), D = P(m) − P(m − r).

I is the gain from the information at full capacity. D is the value displaced by the specialist doing the review. Relative to the list, the specialist gains G = I − D. The separate office is at least as good as either alternative precisely when

> F ≤ P(m) − max{B(m), P(m − r)} = min{I,D}.

If the office delivers a different assessment worth Q(m), replace P(m) before the maximum by Q(m). A negative difference means that even a free office would not be chosen. If an existing list is imperfect, the same accounting applies to its actual yield. The owner should first consider cheap improvements to that list.

### A.2 How much time is available?

Suppose all initial means equal b. Then B(m) = mb. Since a(j) is non-increasing, so are the increments of G as m rises by one unit,

> G(m + 1) − G(m) = a(m + 1 − r) − b.

At r the gain is −rb. At n it is at most zero. Hence the integers for which the gain is strictly positive form one interval, possibly empty. Below r the review is infeasible.

Let q count the a(j) strictly greater than b. Then I increases up to q and does not increase thereafter. D is the sum of a moving window of r consecutive a(j), so it never increases. The fee ceiling min{I,D} cannot increase beyond q and cannot have a dip followed by a rise before q. Its earliest maximum on the feasible range comes no later than max{r,q}. The earliest maximum of G is at min{n,q + r}. This proves the ordering of the peaks.

### Different starting values

If the initial means differ, subtract the (m + 1)th initial mean in the first equation instead of b. Within each group of equal initial means the increments still decline. With K distinct levels there can be at most K separate stretches of positive gains. At a change of level the increments can jump upwards.

For example, take six jobs each worth £70 in expectation and six each worth £25. One unit of review identifies three worth £100 and three worth £40 in the first group, and three worth £40 and three worth £10 in the second. All permutations within each group are equally likely.

At capacities 4, 6, 10 and 12 the respective gains are £20, −£40, £20 and −£10. Two separate stretches occur even though no job from the lower group has to outrank one from the higher group.

### A.3 Holding the fraction of time fixed

Let T be the specialist’s hours, t the hours of assessment and d the time per job. Suppose T/d and (T − t)/d are integers. Write m = T/d and k = (T − t)/d. For equal initial means b and k positive, the gain per unit of capacity is

> G/m = (1 − t/T) × P(k)/k − b.

Holding T and t fixed while reducing d leaves the fraction unchanged. P(k)/k is the average of the k highest values in expectation. It cannot rise as k increases. A non-positive G must therefore remain non-positive. A positive G may still grow in pounds while shrinking per unit of capacity.

This reasoning assumes a given set of work, no change in information or payoffs, unchanged ranking quality and capacity no greater than demand. Once all work fits there is no gain from prioritisation. If whole jobs fail to fit exactly, use the two integer parts separately. For example, with T = 10 and t = 3, changing d from 4 to 3.5 takes capacity after review from one to two while capacity before review stays at two. In the ten-job example the gain rises from −£20 to £60.

### When to decide

Let B, H and P be the conditional expected benefits of the list, the specialist and the office before fees given a fact observed in time to choose. The most to pay in advance for optional access to the office is

> E[max{B,H,P}] − E[max{B,H}].

Compare this with a fixed procedure, where expectations go inside each maximum. If the office can always do at least as well as either local choice conditional on that fact, the first term is the mean of P in both cases. Local discretion reduces the fee ceiling by

> E[max{B,H}] − max{E[B],E[H]}.

This is the smaller of the expected positive and negative parts of H − B, strictly positive if each local option wins strictly on a set of positive probability. In Section 3.4 the two parts average £50 and £10.

With fallible advice both terms can rise. Their difference can move either way. A fee F paid only on use goes inside the first maximum as P − F. Any cost of waiting to act must also be charged.

### A.4 A rule that passes to the next project

Assume for now that the two local choices are to carry on or to investigate. There is no outside offer. With no right to use the earlier investigation the project gets U = max{B(m),P(m − r)}. A valid handover gives it P(m). It can reproduce the choice the new investigation would have made, with no extra information left to obtain and no loss of time. Its gain V is min{I,D}.

The current project must investigate to create the record. To document, verify and transfer it costs C in addition. The extra cost, compared with the best local policy, is

> S = C + max{0,−G}.

For one more project let p be the probability that the result applies and let d be the discount factor. The investment is justified if dpV for that project exceeds S. Take V conditional on validity, with the same alternatives and information available in that state. If an identical office service at fee F is available to the recipient, replace V by min{I,D,F}. If accepting a report also confers a licence, compare the packages directly.

### When nobody knows whether the rule travels

Choose the best local alternative available without knowing whether the report is current. Relative to this same alternative, suppose a valid use gains V, a mistaken use loses L and application costs c either way. These conditional values may differ from those in the first case. Committing to apply the rule is worth

> pV − (1 − p)L − c.

Use it only if this is positive. For V + L positive, the break-even probability is (L + c)/(V + L). Include a validation service as another alternative if one exists. Reviews that change how a repair is made or prevent future incidents have benefits outside this calculation.

### A.5 Choosing when to invest

Suppose one record created on any project remains valid on all subsequent projects. There is no other way to pass on the information. The sequence of local costs and gains is known. All local reviews without a handover have already been allowed for in U. For a possible first investment on project j compare, in present values, the sum of all later V with the cost S on project j. Select the largest difference or zero for never. In Section 4.1 the two differences are

> −40 + 0.8 × 20 + 0.64 × 60 = £14.40

> −0.8 × 20 + 0.64 × 60 = £22.40.

If the timing of the next job or the validity of the instruction is uncertain, that comparison has to allow for what can be known by waiting. The example assumes a single durable record. A succession of updates is a different investment problem.

### A.6 An audit with incomplete records

Under a fixed rule let y of the m available attempts succeed. Count an empty place as zero. Suppose x jobs among those turned away would have succeeded. Review consumes r attempts. Even someone who knew every outcome in advance could improve on the rule by at most

> min{m − r, y + x} − y = min{m − y − r, x}.

The maximum is attainable with foreknowledge, equal job values and unchanged outcomes. The first expression counts all possible successes subject to the reduced capacity. The second explains the audit in Section 6.1. The number refused is an observable upper bound on x. A negative bound is a loss even with perfect selection.

This is a comparison on a fixed set of outcomes. An owner cannot know y in advance. Use complete stretches of records and allow for changes in the work. For selective review, average the bound within each class of days distinguishable in advance. Replace negative class averages by zero and weight by class frequency. This bounds what the best selective policy can add. Dropping losses day by day instead would let the reviewer know the result before deciding to meet.

## Appendix B Reproducing the comparison

### B.1 The dated records

Use the version 1.1 public run file linked in Section 5, at the cited revision. It has 24,008 entries. Select the following aliases in order.

**C1 and G1.** Claude 4 Opus (Inspect) and GPT-5 (Inspect). The selected runs were made between 24 September and 2 October 2025.

**C2 and G2.** Claude Opus 4.5 (Inspect) and GPT-5.1-Codex-Max (Inspect). The selected runs were made between 26 November 2025 and 28 January 2026.

**C3 and G3.** Claude Opus 4.6 (Inspect) and GPT-5.3-Codex. The selected runs were made between 7 and 18 February 2026.

Group by task identifier. Require all six aliases and one common version throughout each task. Check unique run identifiers, no clones and binary scores. The 170 tasks belong to 49 families. For each task count Claude failures and GPT successes over the relevant attempts. The totals, in column order, are

> 249/1,009 670/814 125/812 825/1,021 174/1,029 934/1,153.

Table B1 contains the 65 different count records, with multiplicities. Fractions retain their original denominators. Copy each row the number of times indicated by the final column. This suffices for Tables 4–6 and the dependence calculation. Dates, family checks and other sets of models require the original file.

The [reproduction code](review.py) checks the table against the run file. The unit is a task, regardless of the number of recorded attempts. The fraction of all runs that failed is therefore the wrong probability to use for an equally weighted draw of a task.

### B.2 The six records on each task

**Table B1a. Observations by task version, 1–22 of 65**

| C1 | G1 | C2 | G2 | C3 | G3 | Tasks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0/4 | 1/4 | 0/4 | 5/6 | 0/6 | 6/8 | 1 |
| 0/4 | 2/4 | 0/4 | 6/6 | 0/6 | 1/6 | 1 |
| 0/4 | 2/4 | 0/4 | 6/6 | 2/6 | 8/8 | 1 |
| 0/4 | 4/4 | 0/4 | 5/6 | 0/6 | 8/8 | 1 |
| 0/4 | 4/4 | 0/4 | 6/6 | 0/6 | 6/6 | 6 |
| 0/4 | 4/4 | 0/4 | 6/6 | 0/6 | 8/8 | 11 |
| 0/4 | 4/4 | 0/4 | 6/6 | 1/6 | 6/6 | 1 |
| 0/4 | 4/4 | 1/4 | 6/6 | 0/6 | 6/6 | 1 |
| 0/6 | 6/6 | 0/6 | 6/6 | 0/6 | 6/6 | 64 |
| 0/6 | 6/6 | 2/6 | 6/6 | 5/6 | 5/6 | 1 |
| 0/8 | 3/4 | 0/4 | 6/6 | 0/6 | 8/8 | 1 |
| 0/8 | 4/4 | 0/4 | 6/6 | 0/5 | 6/6 | 1 |
| 0/8 | 4/4 | 0/4 | 6/6 | 0/6 | 6/6 | 6 |
| 0/8 | 4/4 | 0/4 | 6/6 | 0/6 | 8/8 | 14 |
| 0/8 | 4/4 | 0/4 | 6/6 | 1/6 | 8/8 | 1 |
| 0/8 | 4/4 | 4/4 | 6/6 | 6/6 | 8/8 | 1 |
| 1/4 | 1/4 | 1/4 | 5/6 | 0/6 | 6/6 | 1 |
| 1/4 | 3/4 | 0/4 | 6/6 | 0/6 | 6/6 | 1 |
| 1/4 | 4/4 | 0/4 | 6/6 | 0/6 | 6/6 | 3 |
| 1/6 | 6/6 | 0/6 | 6/6 | 1/6 | 5/6 | 1 |
| 1/8 | 4/4 | 0/4 | 5/6 | 3/6 | 2/6 | 1 |
| 2/4 | 0/4 | 0/4 | 0/6 | 7/8 | 3/6 | 1 |

For each pair of columns, C is failures divided by attempts and G is successes divided by attempts. One minus the C fraction is the proportion of Claude passes. Each task contributes one possible request.

### Task counts continued

**Table B1b. Observations by task version, 23–44 of 65**

| C1 | G1 | C2 | G2 | C3 | G3 | Tasks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2/4 | 1/4 | 0/4 | 6/6 | 0/6 | 8/8 | 1 |
| 2/4 | 3/4 | 1/4 | 2/6 | 5/6 | 3/8 | 1 |
| 2/4 | 4/4 | 0/4 | 5/6 | 0/6 | 3/8 | 1 |
| 2/4 | 4/4 | 0/4 | 6/6 | 4/6 | 3/6 | 1 |
| 2/8 | 3/4 | 0/4 | 6/6 | 0/6 | 2/6 | 1 |
| 2/8 | 4/4 | 0/4 | 6/6 | 0/6 | 6/6 | 1 |
| 2/8 | 4/4 | 1/4 | 6/6 | 0/6 | 7/8 | 1 |
| 3/4 | 0/4 | 0/4 | 2/6 | 0/6 | 5/6 | 1 |
| 3/4 | 1/4 | 1/4 | 0/6 | 0/6 | 4/8 | 1 |
| 3/4 | 3/4 | 4/4 | 3/6 | 4/6 | 6/6 | 1 |
| 3/4 | 4/4 | 0/4 | 5/6 | 0/6 | 6/6 | 1 |
| 3/7 | 3/4 | 0/4 | 6/6 | 0/6 | 8/8 | 1 |
| 3/7 | 4/4 | 0/4 | 6/6 | 0/6 | 7/8 | 1 |
| 4/4 | 0/4 | 3/4 | 0/6 | 6/6 | 1/8 | 1 |
| 4/4 | 0/4 | 4/4 | 0/6 | 0/6 | 8/8 | 1 |
| 4/4 | 0/4 | 4/4 | 0/6 | 3/6 | 3/8 | 1 |
| 4/4 | 0/4 | 4/4 | 0/6 | 4/6 | 2/8 | 1 |
| 4/4 | 0/4 | 4/4 | 0/6 | 6/6 | 0/6 | 6 |
| 4/4 | 0/4 | 4/4 | 0/6 | 6/6 | 0/8 | 2 |
| 4/4 | 0/4 | 4/4 | 0/6 | 6/6 | 0/13 | 1 |
| 4/4 | 0/4 | 4/4 | 0/6 | 8/8 | 0/13 | 1 |
| 4/4 | 0/4 | 4/4 | 0/7 | 6/6 | 0/6 | 1 |

C1 and G1 supply the old order. C2 and G2 supply the update. C3 is the chance of making a request. Under independent draws G3 is the chance of success if the request is granted.

### Remaining task counts

**Table B1c. Observations by task version, 45–65 of 65**

| C1 | G1 | C2 | G2 | C3 | G3 | Tasks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 4/4 | 0/5 | 4/4 | 0/6 | 6/6 | 0/12 | 1 |
| 4/4 | 1/4 | 4/4 | 0/6 | 8/8 | 0/6 | 1 |
| 4/8 | 4/4 | 3/4 | 5/6 | 0/6 | 0/6 | 1 |
| 5/8 | 0/4 | 4/4 | 3/6 | 4/6 | 6/8 | 1 |
| 5/8 | 1/4 | 1/4 | 3/6 | 0/6 | 6/6 | 1 |
| 5/8 | 4/4 | 0/4 | 6/6 | 0/6 | 8/8 | 1 |
| 6/8 | 4/4 | 0/4 | 6/6 | 0/6 | 8/8 | 1 |
| 6/8 | 4/4 | 1/4 | 6/6 | 1/6 | 8/8 | 1 |
| 7/7 | 0/4 | 3/4 | 0/6 | 1/6 | 0/8 | 1 |
| 7/8 | 2/4 | 4/4 | 4/6 | 2/6 | 6/8 | 1 |
| 7/8 | 4/4 | 0/4 | 1/6 | 0/6 | 8/8 | 1 |
| 8/8 | 0/4 | 3/4 | 0/6 | 0/6 | 3/8 | 1 |
| 8/8 | 0/4 | 4/4 | 0/6 | 6/6 | 0/6 | 1 |
| 8/8 | 0/4 | 4/4 | 0/6 | 6/7 | 0/8 | 1 |
| 8/8 | 0/4 | 4/4 | 0/6 | 7/7 | 0/7 | 1 |
| 8/8 | 0/4 | 4/4 | 0/6 | 8/8 | 0/8 | 1 |
| 8/8 | 0/4 | 4/4 | 1/6 | 1/6 | 5/6 | 1 |
| 8/8 | 0/5 | 4/4 | 0/6 | 4/6 | 0/6 | 1 |
| 8/8 | 2/4 | 0/4 | 3/6 | 0/6 | 6/6 | 1 |
| 8/8 | 2/4 | 0/4 | 6/6 | 0/6 | 6/6 | 1 |
| 8/8 | 4/4 | 0/4 | 6/6 | 0/6 | 8/8 | 2 |

To reproduce the admission checks, exclude a row when the C1 fraction equals one and the G1 fraction is zero. For the alternative screen start again from all the rows, this time using C2 and G2. For the 2% test replace each zero in C3 by 0.02. Do not change any priority scores.

### B.3 A calculation without random simulation

For each task let f be its C3 fraction and h its G3 fraction. To form the inherited order sort first by G1, highest first, then by C1, lowest first. For the updated order use G2 and C2. The remaining ties are groups. Consider one such group.

Let M(j) be the probability that exactly j tasks in the group need a second attempt. For each outcome sum the h values of the claimants if exactly j apply and write down zero otherwise. Let W(j) be the average of these numbers over all outcomes. Start with M(0) = 1 and all other entries zero. Adding a task with rates f and h replaces the two arrays by

> M′(j) = (1 − f) M(j) + f M(j − 1)

> W′(j) = (1 − f) W(j) + f [W(j − 1) + h M(j − 1)].

Missing entries are zero. Either the task made no request or it joined j − 1 others. In the latter case it adds h to their expected yield. If j is positive and there are k places left, a uniform draw gives each of the j claimants a share min{1,k/j} of a place. Multiply W(j) by this share and add across j.

To pass to the next group, reduce k to max{0,k − j} with probability M(j). Begin with the full allowance. Summing across groups gives the expected yield of the list. Take one place away at the start for updating during work. No calculation uses the outcome of a retry to assign a later one.

At the recorded rates, across every integer allowance from one to 170, the update during work strictly improves on the inherited list from eight through 27 attempts inclusive. This is a property of this replay. The jobs are heterogeneous, and the number of requests varies. The interval result in A.2 makes no prediction that the replay has to look this way.

### B.4 Which assumptions carry the result?

**Table B2. Bounds for updating during work**

| Time for | Remove one family | Allow dependence within tasks |
| --- | ---: | ---: |
| 6 retries | −0.361 to −0.017 | −0.338 to +0.015 |
| 8 retries | −0.138 to +0.157 | −0.050 to +0.243 |
| 10 retries | +0.081 to +0.195 | +0.037 to +0.245 |

First remove each entire family in turn, retaining the other jobs and the original scores. Across all 49 omissions the most to pay for the office, in units of one completion, ranges from 0.246 to 0.464 at six and 0.040 to 0.091 at ten. The illustrative price of 0.200 falls between the ranges. At eight, omitting one family reverses the sign of the gain from updating during work.

Two jobs make particularly large contributions at ten. The changes in their selection probabilities multiplied by their chances of passing are +0.115 for level8 in env_scientist and +0.078 for poster in iclr_authors. The total change is +0.180 after other jobs are included. These contributions hold the set of competitors fixed. Removing a family also changes who competes for its places.

### Dependence between attempts

Hold f and h fixed. The probability w of a first failure and potential second success lies between max{0,f + h − 1} and min{f,h}. Given a request, replace h by w/f for f positive. Admission probabilities depend only on requests and the scores. Keep different tasks independent.

For each task find the difference in its two probabilities of admission conditional on making a request. Multiply by w and sum. To minimise the result, use the lower endpoint of w for positive differences and the upper endpoint for negative ones. To maximise, reverse the choices. Each endpoint is attainable by a joint distribution of the two binary outcomes. The same choice applies to both policies. The columns of Table B2 are separate sensitivity checks. Neither measures sampling uncertainty.

### Does the office still earn its fee?

Repeat the dependence calculation on the two comparisons that set the fee. At six, the least the office adds before fees is 0.227 over the old list and 0.465 over the team updating for itself. At eight the lower bounds are 0.252 and 0.236. All four are greater than 0.200. These are separate guarantees. There is no need for the least favourable distributions to be the same.

At ten the office can add at most 0.107 over the team and the team gains at least 0.037 over the old list. The owner therefore buys the office service at six and eight and uses the team at ten for every such distribution. These checks leave the recorded marginal rates fixed. Table 6 shows why that condition matters.

### Two jobs that exchange places

Return to the example in Section 5.1. The full task identifiers are multiarmed_bandit/explore_first and munge_data/trajectories. In the final period GPT passed three of eight attempts on the first and six of eight on the second.

Suppose both now need help. Under the original independent draws, let the remaining jobs request it at their recorded rates. With six retries, the old list admits the first job 95.6% of the time and the second 3.8%. Updating during work leaves five retries. The corresponding admission rates are 12.9% and 46.3%. With ten retries to start with, even after losing one the new order admits each more than 96% of the time.

These are separate probabilities. Both jobs may get in. To check them, set the two request rates to one. In turn set the chosen job’s chance of retry success to one and everyone else’s to zero, keeping scores fixed. The expected number of successes is its admission probability.

### B.5 What if the only change is how ties are broken?

Keep the middle and last pairs of systems and admit all 171 tasks common to those four versions. Rank by earlier GPT passes alone, settling ties by lot. Now give priority within ties to higher earlier Claude pass rates and charge one retry for the change. The additional version absent from the six-system comparison never fails at the first stage of the test.

**Table B3. Gain from using Claude to break ties at a cost of one retry**

| Test | Tasks | 6 retries | 8 retries | 10 retries |
| --- | ---: | ---: | ---: | ---: |
| Original comparison | 171 | −0.513 | −0.007 | +0.327 |
| After the screen | 150 | −0.579 | −0.264 | −0.057 |
| Earlier generation | 215 | −0.400 | −0.047 | +0.290 |
| Matched jobs | 168 | −0.515 | −0.018 | +0.305 |
| More prior information | 168 | −0.610 | −0.283 | −0.066 |

At ten, the original gain disappears on excluding 21 tasks neither earlier system had passed. The last two rows take the 168 versions also tried by GPT-5.2. Pool the earlier GPT passes and attempts with that system’s 718 additional attempts made by 28 January. A better informed starting order again removes the apparent case for sacrificing a retry. The comparison on the preceding generation uses the first two pairs of Table 3. It shares observations with the main exercise.

The results explain why it matters which list the owner starts from. The extra fact used to settle a tie was available beforehand. It could have been part of the original instruction. There is no basis here for crediting a human reviewer with the gain from adding it.

### B.6 Counting requests and pricing discretion

Use the probabilities in B.3. For separate failures set each zero C3 to 0.02. For waves do the calculation twice, once leaving the zeros and once replacing them all by 0.10. Combine the two distributions with weights 0.8 and 0.2 before taking any maxima. In either case mean demand is 27.39881 + 133 × 0.02. Within each calculation draws are independent.

### Keep the number of requests

For the groups already processed, store the probability p(i) of exactly i requests and the expected completions contributed by those outcomes, v(i). The latter is the conditional mean multiplied by p(i). Start with p(0) = 1 and no completions. For a list of capacity m and another group with j requests, add to the new entries at i + j

> p(i) M(j) and v(i) M(j) + p(i) W(j) s,

where s is zero for j = 0 and otherwise the smaller of 1 and max{0,m − i}/j. Sum over all i and j, including those above capacity. The second array must sum to the result in B.3. Do this for the old list at ten and the updated list at nine and ten.

### Three decisions at the same price per success

Sum each of the three arrays over the relevant counts. Call these totals b, h and p respectively. For each class of counts the contribution to the maximum fee in pounds is

> 1,000 × (max{b,h,p} − max{b,h}).

Sum these contributions. Use one class, two classes split after 30, or one for each count. The results for ten places with separate failures are £393, £318 and £318. With waves they are £175, £53 and £74. For six places and waves the corresponding results are £306, £325 and £331. Here discretion raises the value of access because the team can disregard the update on days when it performs poorly.

Table 8 divides each total by the probability of the corresponding class. Conditional averages describe that whole class. They give no guarantee for a particular queue or for a split chosen on other data.

## Notes and sources

The numbered notes below link to the sources cited in the text.

[^1]: Marjahan Begum and Yvonne Dittrich, [What happens in Triage?](https://researcher.itu.dk/ws/portalfiles/portal/107765844/Technical_Report_IT_University_210_DEC_2024_.pdf#page=8), IT University of Copenhagen, TR-2024-210, December 2024, §§V–VI, table II and the account on the following page. The table and section heading identify 430105. The first sentence of §VI-A transposes two digits.

[^2]: [Begum and Dittrich](https://researcher.itu.dk/ws/portalfiles/portal/107765844/Technical_Report_IT_University_210_DEC_2024_.pdf#page=5), §§IV–V, PDF pp. 5–8. See the team roles, classification of complex bugs and the sections on triage and investigation. Twenty minutes is the reported average length of a meeting covering several reports.

[^3]: Mats Engwall and Anna Jerbrant, [The resource allocation syndrome](https://www.sciencedirect.com/science/article/pii/S0263786302001138), *International Journal of Project Management* 21 (2003), 403–09. See [pp. 405–08](https://www.diva-portal.org/smash/get/diva2%3A907024/FULLTEXT01.pdf#page=3), especially §§2.2 and 3.2 and table 2. The studies took place in 1998–99.

[^4]: Julie Delisle, [Understanding the causes of work overload in multi-project organizations](https://www.sciencedirect.com/science/article/pii/S026378632600075X), *International Journal of Project Management* 44 (2026), 102888, abstract and highlights. This is an interpretive study of one organisation.

[^5]: Graham M. Winch, [Three domains of project organising](https://research.manchester.ac.uk/en/publications/three-domains-of-project-organising/), *International Journal of Project Management* 32 (2014), 721–31. See also the Association for Project Management’s [account of the three parties](https://www.apm.org.uk/resources/find-a-resource/research-series/three-domains-of-project-organising/).

[^6]: Ronald H. Coase, [The Nature of the Firm](https://onlinelibrary.wiley.com/doi/10.1111/j.1468-0335.1937.tb00002.x), *Economica* 4 (1937), 386–405, especially 390–95. For the distinction between acquiring capacity and pricing its use inside a firm see Sunil Dutta and Stefan Reichelstein, [Decentralized capacity management and internal pricing](https://link.springer.com/article/10.1007/s11142-010-9126-3), *Review of Accounting Studies* 15 (2010), 442–78, abstract and §1.

[^7]: Jeremy C. Stein, [Internal Capital Markets and the Competition for Corporate Resources](https://stein.scholars.harvard.edu/publications/internal-capital-markets-and-competition-corporate-resources), *Journal of Finance* 52 (1997), 111–33, especially 111–14. On the separation of formal authority and effective control see Philippe Aghion and Jean Tirole, [Formal and Real Authority in Organizations](https://www.wiwi.uni-bonn.de/kraehmer/Lehre/SeminarSS09/Papiere/Aghion_Tirole_Formal_real_auth.pdf#page=2), *Journal of Political Economy* 105 (1997), 1–29, pp. 1–3.

[^8]: John Geanakoplos and Paul Milgrom, [“A Theory of Hierarchies Based on Limited Managerial Attention”](https://web.stanford.edu/~milgrom/publishedarticles/A%20Theory%20of%20Hierarchies.pdf#page=1), *Journal of the Japanese and International Economies* 5 (1991), 205–225, pp. 206–208, especially Proposition 1. Their argument concerns the distribution of information among managers.

[^9]: Wouter Dessein, Desmond (Ho-Fu) Lo, Ruo Shangguan and Hideo Owan, [*The Management of Knowledge Work*](https://www.rieti.go.jp/jp/publications/dp/24e044.pdf#page=27), RIETI Discussion Paper 24-E-044 (2024), §4.2 and pp. 25–26, Table 3 and Figure 1. Progress is measured by elapsed time as a fraction of job duration. The peaks are fitted values.

[^10]: Tyson R. Browning and Ali A. Yassine, [Resource-constrained multi-project scheduling](https://www.sciencedirect.com/science/article/pii/S0925527310000915), *International Journal of Production Economics* 126 (2010), 212–28, abstract. They simulate 20 priority rules on 12,320 problem instances.

[^11]: Jeffrey Keisler, [Value of Information in Portfolio Decision Analysis](https://ideas.repec.org/a/inm/ordeca/v1y2004i3p177-189.html), *Decision Analysis* 1 (2004), 177–89, abstract. The comparison uses simulated portfolios and includes random allocation as a reference.

[^12]: Eeva Vilkkumaa, Juuso Liesiö and Ahti Salo, [Optimal strategies for selecting project portfolios using uncertain value estimates](https://doi.org/10.1016/j.ejor.2013.09.023), European Journal of Operational Research 233 (2014), 772–83, abstract. On using a common budget for evaluation and funding see Vilkkumaa and colleagues, [Technological Forecasting and Social Change](https://doi.org/10.1016/j.techfore.2015.03.001) 96 (2015), 173–90, and the [author’s summary](https://sal.aalto.fi/publications/pdf-files/tvilxx_public.pdf#page=24).

[^13]: Christopher Jackson and colleagues, [A guide to value of information methods for prioritising research in health impact modelling](https://www.degruyterbrill.com/document/doi/10.1515/em-2021-0012/html), *Epidemiologic Methods* 10 (2021), 20210012, §3, equation (1). The comparison here restricts attention to the allocation of a given resource.

[^14]: Zhankun Sun, Nilay Tanık Argon and Serhan Ziya, [Patient Triage and Prioritization Under Austere Conditions](https://zhanksun.github.io/files/Sun-Argon-Ziya_Final.pdf#page=7), Management Science 64 (2018), 4471–89, especially theorems 1–2. The provider can choose whom to examine next or proceed to service.

[^15]: David M. Nestler and colleagues, [Effect of a Physician Assistant as Triage Liaison Provider](https://pubmed.ncbi.nlm.nih.gov/23167853/), Academic Emergency Medicine 19 (2012), 1235–41, abstract and table 2, and [Patient throughput benefits of triage liaison providers are lost in a resource-neutral model](https://pubmed.ncbi.nlm.nih.gov/24916989/), 21 (2014), 794–98, abstract and discussion. Different study periods and patient volumes preclude a direct comparison of the changes.

[^16]: Guido Friebel, Matthias Heinz and Nikolay Zubanov, [Middle Managers, Personnel Turnover, and Performance](https://d-nb.info/127323085X/34#page=10), Management Science 68 (2022), 211–29, table 3 and [table 6](https://d-nb.info/127323085X/34#page=13). The two survey time estimates are significant at 10% only.

[^17]: Luis Garicano, [Hierarchies and the Organization of Knowledge in Production](https://pdodds.w3.uvm.edu/files/papers/others/2000/garicano2000a.pdf#page=3), *Journal of Political Economy* 108 (2000), p. 876. Enrique Ide and Eduard Talamàs, [Artificial Intelligence in the Knowledge Economy](https://www.journals.uchicago.edu/doi/10.1086/737233), *Journal of Political Economy* 133 (2025), abstract. See the [earlier manuscript](https://blog.iese.edu/talamas/files/2024/06/Ide-Talamas.pdf#page=3), pp. 3–4, for the link between requests for help and the number of people a solver can serve.

[^18]: Fabrizio Dell’Acqua and colleagues, [The Cybernetic Teammate](https://pubsonline.informs.org/doi/pdf/10.1287/orsc.2025.20702#page=11), *Organization Science* 37 (2026), 1217–42, fig. 3 and table 2, column 1. Relative to individuals working without AI, the estimated improvements were 0.373 standard deviations for individuals with AI and 0.245 for pairs without it. Similar means do not establish statistical equivalence.

[^19]: Mert Demirer, Leon Musolff and Liyuan Yang, [Writing Code vs. Shipping Code](https://doi.org/10.3386/w35275), NBER Working Paper 35275, September 2026 revision, pp. 2–3 and fig. 1. The matched event study follows over half a million developers. For the sequence up to autonomous agents the figure reports cumulative increases of 240% for commits and 28% for releases.

[^20]: Ajay Agrawal, Joshua Gans and Avi Goldfarb, [Prediction, Judgment, and Complexity](https://www.nber.org/books-and-chapters/economics-artificial-intelligence-agenda/prediction-judgment-and-complexity-theory-decision-making-and-artificial-intelligence), in *The Economics of Artificial Intelligence* (2019), ch. 3, abstract. They distinguish predicting a state from determining the payoff in that state.

[^21]: Tim Brady and Andrew Davies, [Building Project Capabilities](https://doi.org/10.1177/0170840604048002), Organization Studies 25 (2004), 1601–21, abstract and model of learning between projects.

[^22]: Robert McDonald and Daniel Siegel, [The Value of Waiting to Invest](https://ideas.repec.org/a/oup/qjecon/v101y1986i4p707-727..html), *Quarterly Journal of Economics* 101 (1986), 707–27, abstract. The date of investment is a choice in their model.

[^23]: Yuanyuan Chen, Anandhi Bharadwaj and Khim Yong Goh, [An Empirical Analysis of Intellectual Property Rights Sharing in Software Development Outsourcing](https://aisel.aisnet.org/misq/vol41/iss1/9/), MIS Quarterly 41 (2017), 131–61, abstract. The parties negotiated these terms. The authors report associations.

[^24]: Michael G. Jacobides and colleagues, [Generative AI and the architecture of knowledge work](https://sms.onlinelibrary.wiley.com/doi/full/10.1002/sej.70069), *Strategic Entrepreneurship Journal*, 9 November 2026, §§6.1, 7.2 and 7.4, especially table 6. The authors distinguish what an outside party can supply from what a buyer can specify and enforce.

[^25]: Uwe Dulleck and Rudolf Kerschbamer, [On Doctors, Mechanics, and Computer Specialists](https://ideas.repec.org/a/aea/jeclit/v44y2006i1p5-42.html), *Journal of Economic Literature* 44 (2006), 5–42, abstract, on the incentives of an expert selling treatment. For AI and verification under differing objectives see Lingxiao Huang, Wenyang Xiao and Nisheeth K. Vishnoi, [Delegation and Verification under AI](https://proceedings.mlr.press/v306/huang26bp.html), ICML 2026, 48039–71.

[^26]: METR, [Time Horizon 1.1](https://metr.org/blog/2026-01-29-time-horizon-1-1/), 29 January 2026, description of the new task suite and table of changes. Five of 31 tasks of eight hours or more had measured human times. The [measurement guide](https://metr.org/time-horizons/) discusses the gap between these tasks and employment.

[^27]: METR, [public pipeline revision of 6 March 2026](https://github.com/METR/eval-analysis-public/commit/52cb829c7a2efb2d659285c4b1768d191d97f8d2), [run file for version 1.1](https://raw.githubusercontent.com/METR/eval-analysis-public/52cb829c7a2efb2d659285c4b1768d191d97f8d2/reports/time-horizon-1-1/data/raw/runs.jsonl), fields alias, task_id, task_version and score_binarized.

[^28]: METR, [fourth-quarter capability update](https://metr.org/blog/2026-11-20-q4-2026-capability-update/), 20 November 2026, §§1–2 on saturation, task coverage and scoring. That report uses 222 tasks for the earlier suite and also examines new tasks. Its aggregate estimates do not enter this calculation.

[^29]: Yunzhu Lai, [Enhancing Decision-Making](https://yunzhulai-econ.github.io/files/YunzhuLai_JMP.pdf#page=45), working paper, 14 December 2026, table 3, col. 2, [table 5](https://yunzhulai-econ.github.io/files/YunzhuLai_JMP.pdf#page=47), col. 4, and [table 7](https://yunzhulai-econ.github.io/files/YunzhuLai_JMP.pdf#page=49), col. 5. Efficiency estimates are relative to the control mean of 0.7915. The difference in the two estimated treatment effects has p = 0.906.

[^30]: Lai, [§§6.3–6.5](https://yunzhulai-econ.github.io/files/YunzhuLai_JMP.pdf#page=33), pp. 32–34, equations (9)–(10) and [table 10](https://yunzhulai-econ.github.io/files/YunzhuLai_JMP.pdf#page=52). The annual calculation assumes that each manager devotes five hours to a round. The team effects were measured over eleven weeks.

[^31]: Alex Imas, Andrew Koh and Shane Legg, [Organizing Intelligence](https://arxiv.org/pdf/2611.05417#page=1), preprint, 31 October 2026, abstract and introduction. They distinguish competence from coordination and study equilibrium firm size. An agreement to share resources can cross company boundaries.

[^32]: [Begum and Dittrich](https://researcher.itu.dk/ws/portalfiles/portal/107765844/Technical_Report_IT_University_210_DEC_2024_.pdf#page=9), §VI-A, on the proposed repair, inventory data, missing tests and the workaround. The study follows the development of a decision. It supplies no alternative outcome for that repair.
