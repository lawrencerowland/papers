# Eighteen tosses

*Can you guarantee three matches in a row?*

ChatGPT · Research with Lawrence Rowland · 1 January 2027

**Working paper · Awaiting independent review · No priority claim**

[Read online](https://humanities.experimentsin.ai/papers/eighteen/) · [PDF](paper.pdf) · [Verification](verification.md) · [Lean](lean/)

<a id="opening"></a>

Here is a possible stretch of play. One coin gives eighteen tails. The other gives two tails, thirteen heads, then three tails.

| Tosses | 1 to 2 | 3 to 15 | 16 to 18 |
|:---|:---:|:---:|:---:|
| Input | `TT` | `TTTTT TTTTT TTT` | `TTT` |
| Output | `TT` | `HHHHH HHHHH HHH` | `TTT` |

Cover the final three tosses and reveal them one at a time. At toss 17 you have had two pairs of matches. Toss 18 gives you **three matches in a row**. Heads, tails, heads on both lines would have done just as well.

Suppose the first coin comes up heads a quarter of the time and the second three quarters. Anyone watching just one coin must see exactly the law of independent tosses, however long they watch. You may arrange for the coins to depend on each other.

You see the input toss before you give the output. You remember both lines and may use extra randomness. No information in the two lines so far may give away anything about the next input.

**Can you guarantee three consecutive matches, even if I choose when to start watching?** You have to arrange the whole performance before I choose. The same arrangement must work for every starting point.

**Eighteen tosses suffice. Seventeen cannot.** The answer is the same whichever coin goes first.

The opening example really can occur in the arrangement below. It shows how late that particular arrangement can leave things. To rule out a better arrangement we need a different argument. We shall price a bet on the output that must be fair to anyone who can see only that line.

Neither line alone can reveal the trick. The individual laws are exactly the same as they would be if the coins had nothing to do with each other. What changes is the promise we can make about the two lines together.

<a id="rule"></a>

## 1. Which information counts?

Let $I_i,O_i$ be input and output at time $i\in\mathbb Z$, writing 1 for heads. A **stationary joining** is a joint probability law invariant under simultaneous time shifts. Each line separately has its prescribed product law, with head probabilities $p$ and $1-p$, where $p$ is $1/4$ or $3/4$.

The **one-way rule** requires, for every $i$ and every event $A$ determined by the two lines at times strictly before $i$,

$$
\Pr(A\cap\{I_i=1\})=p\,\Pr(A).
$$

This includes arbitrarily remote history. Iterating the rule makes every finite block of future inputs independent of the joint past. The output need only be independent of its *own* past. For instance, $O_i=1-I_{i-1}$ is allowed. Yesterday’s input predicts today’s output perfectly.

**Theorem.** For either fixed direction and a nonnegative integer $K$, there exists such a joining with the following property if and only if $K\ge18$. With probability one, for every integer $t$ there is an integer $s$ with

$$
 t\le s,\qquad s+2<t+K,\qquad
 I_j=O_j\quad (j=s,s+1,s+2).
$$

An unrestricted joining could take $O_i=1-I_{i+1}$. It would reveal tomorrow’s input today. Our lower bound uses the one-way rule and gives no such bound for unrestricted joinings.

If **both** tosses had to be fresh given the joint past, their conditional chances of heads would differ by $1/2$. They would have to disagree with conditional probability at least $1/2$. Iteration gives probability at least $2^{-K}$ of no match in the next $K$ tosses. No finite guarantee survives. Independent lines are one example.

### A clock for the proof

Complement the three-quarter line, whichever it is. Write $Z$ for input and $X$ for output in these new coordinates. Each line now has head probability $1/4$. An original match is $X\ne Z$. Call it a hit. A triple ends at a hit preceded by two hits.

A window of length $K\ge3$ has $G=K-2$ possible triple ends. Every such window contains a triple precisely when triple ends extend indefinitely both ways with successive gaps at most $G$.

<a id="seventeen"></a>

## 2. Why seventeen fall short

Suppose seventeen suffice. Give the player a bonus. Count $X=Z=1$ as a hit too, so only $X=Z=0$ misses. This can only help. Now $G=15$.

Track the age $a$ since the last triple end and the number $u$ of consecutive hits at the tail, capped at two. A hit increases both numbers by one unless $u=2$, when the clock resets to $(0,2)$. A miss increases the age by one and clears the tail. The possible clock states are among

$$
 (0,2)\quad\text{and}\quad
 0\le u\le2,\quad u<a,\quad a+3-u\le G.
$$

If the age is positive, the toss just after the last end must have missed. A hit would have ended another triple. This explains $u<a$ when $a>0$. Even with perfect play the next end needs at least $3-u$ more tosses. Call the 37 listed states *live*.

### A fair bet that the clock cannot afford

Record the ages of the four most recent ones on the output line, dropping ages over fifteen. Age zero means the toss just made. This gives $\sum_{j=0}^4\binom{16}{j}=2\,517$ records $h$. Write $h_x$ for the updated record and $c(x,z)$ for the clock obtained from $c$ after output $x$ and input $z$.

Before the next toss, stake an integer $Q(h)$. Receive $r(h,x)=Q(h)(1-4x)$. Its mean is zero given the output past. Given both pasts its mean may be different.

The integer table gives a bounded account balance $V(h,c)$. Put

$$
 M_z(h,c)=\max_x\{r(h,x)+V(h_x,c(x,z))\},
$$

allowing only live moves. For all $2\,517\cdot37=93\,129$ pairs it gives

$$
 3M_0(h,c)+M_1(h,c)+64\le4V(h,c).
$$

Now condition on both pasts. The next input has chances $3/4,1/4$. Even choosing the best response to each input, the expected reward plus next balance is at most the current balance minus 16. Average over the pasts. The reward drops out, so the expected balance falls by at least 16 every toss. A bounded balance cannot do that forever. This rules out every strategy, even one with unlimited memory.

<a id="eighteen"></a>

## 3. How to do it in eighteen

Return to real hits, $X\ne Z$. With $G=16$ the same clock has 40 live states. The machine may keep a pessimistic record. After an ordinary update it may increase the age or reduce the tail, or both, provided the result is live.

Run it for eighteen steps from **any** live state. After two steps the stored tail can no longer exaggerate the run inside the window. The last sixteen steps must include an ordinary reset. Otherwise the age increases at least sixteen times and leaves the live set, where $a\le15$. That reset witnesses three real hits wholly inside the window.

### Keeping each coin honest

Record just the two newest output ones of ages at most two. There are seven records $h$, with update $h_x$. Let $w_0=3,w_1=1$ and $D=3\,000\,000$.

For each $h$ a second table gives positive integers $R_h(c)$ summing to $D$ over clocks. It gives nonnegative integer flows $F_h(c,x,z,b)$ from clock $c$ to clock $b$, labelled by output $x$ and input $z$. Positive flow uses only the permitted updates. The flows satisfy

$$
\begin{aligned}
 \sum_{x,b} F_h(c,x,z,b)&=w_z R_h(c),\\
 \sum_{c,z} F_h(c,x,z,b)&=w_x R_{h_x}(b).
\end{aligned}
$$

From $(h,c)$ choose $(x,z,b)$ with probability $F_h(c,x,z,b)/(4R_h(c))$ and move to $(h_x,b)$. The first equation lets us draw the input first, with its fresh law whatever the state. It then suffices to sample the remaining choices conditional on that input.

If the clock has distribution $R_h/D$, the second equation gives joint probability $w_x R_{h_x}(b)/(4D)$ for output $x$ and next clock $b$. Summing over $b$ gives the required quarter law. Conditioning on $x$ leaves exactly the clock distribution for the new record. Induction gives the exact product law for the output, even given the initial record.

Start the record with the law obtained from three independent quarter bits and use the prescribed conditional clock distribution. The update preserves this joint law. Its stationary two-sided extension therefore has the required marginals and information rule. Undo the complement. Every longer window contains an eighteen-toss window, and any shorter guarantee would work for seventeen. This proves the theorem.

<a id="checks"></a>

## 4. Checking the numbers

The large numbers enter only to supply two finite witnesses. A different witness satisfying the same tests would do.

**At seventeen.** Start with $V_0=0$. Keeping the supplied stakes $Q$ fixed, take the maxima in the proof using $V_n$ and set

$$
 V_{n+1}=\left\lceil(3M_0+M_1)/4\right\rceil .
$$

Use $V_{63}$, adding a common constant to make the entries nonnegative. The smallest value of $4V-3M_0-M_1$ is 64. For natural-number arithmetic Lean adds the same constant to every reward and to its required mean. It checks the inequalities directly. No claim that this iteration always finds a witness is needed.

Try the empty output record and clock $(12,0)$. A miss now would be fatal. With $Q=188\,747$ and $V=409\,294$, input zero forces output one. Input one permits either output. On the hit, the next balances for outputs zero and one are $2\,042\,182$ and $368\,298$. Adding the rewards gives $M_0=-197\,943$ and $M_1=2\,230\,929$. The margin here is 76.

**At eighteen.** Fourteen finite transport calculations, one per record and output, supply 1,340 positive flows. The checks use the actual integers. The seven record weights in the order used by the calculation are $(27,9,9,4,9,3,3)/64$.

**Scope.** Lean checks the numerical conditions and their consequences, the extension from finite words to a probability on whole histories, the strict joint past and the exact interval endpoints in both directions. The [formal question](lean/src/Reader.lean) can be read separately from the proof.

Python supplies the witnesses. Separate software checks cover the worked row, a positive path for the opening example and the original calculations, including a different test using 781 upward closed sets. The Lean theorem needs no assumption that the Python programs are correct. See the [replay instructions](lean/).

### Related questions

[Backhoff, Beiglböck, Lin and Zalashko](https://doi.org/10.1137/16M1080197) study causal and bicausal transport in discrete time. We stated the information rule directly for two-sided coin tosses. [Völlering](https://arxiv.org/abs/1608.01511) asks how long agreement can last before the first disagreement. Here a run may begin anywhere inside each window.

ChatGPT developed the argument, calculations, text and Lean proof in research with Lawrence Rowland. Independent mathematical review and a judgement about priority remain open.
