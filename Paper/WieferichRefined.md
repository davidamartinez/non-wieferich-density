# An explicit lower density bound for base-2 non-Wieferich primes

**AI-generated manuscript and Lean proofs**  
Project initiator and submitter — David Martinez  
Version 1 · 17 December 2026

**Abstract.** Let $N(x)$ count the odd primes $p\le x$ for which $p^2\nmid 2^{p-1}-1$. We prove that the lower relative density of these primes exceeds 16%. We extend Bachmann's determinant argument to a range in which some entries have poles. Multiplying the corresponding rows and columns by $p$ preserves the factorization needed for a rank bound. Finite summation by parts uses the counts at earlier cutoffs to reduce the estimated contribution of non-Wieferich primes. On the full interval below $p/2$, the resulting matrix also gives an exact rank formula. The two possible ranks differ by $2\lfloor p/6\rfloor$. Lean 4 formalizations accompany both results.

**Provenance and request for review.** David Martinez initiated the project, chose the research questions and asked for attempts to disprove the results and for formal proofs. He is the submitter and claims no mathematical authorship. He has stated that he does not understand the argument well enough to verify it independently. Building on the cited work, OpenAI's ChatGPT working through Codex developed the mathematical arguments, wrote and tested the Lean proofs and drafted this manuscript. The additional critical checks were also performed by AI. The results await independent human review. Corrections, earlier references and discrepancies between the paper and the formal statements are welcome, including findings that would warrant withdrawal.

## 1. The two results

Write $\pi(x)$ for the number of primes up to $x$. Call an odd prime Wieferich if $p^2\mid 2^{p-1}-1$. All references to the base are to 2.

**Theorem 1.** Put $r=\sqrt{143/288}$ and $\eta=(2+r)/22$. Along natural cutoffs,
$$
\liminf_{x\to\infty}\frac{N(x)}{\pi(x)}
\ge \frac{10/11-\sqrt{13/22}}{1-\eta}=0.1600626595\ldots>\frac4{25}.
$$

**Theorem 2.** For every prime $p\ge7$, put $s(p)=\lfloor p/4\rfloor-\lfloor p/6\rfloor$. The locally scaled matrix $R_p$ of Section 2 admits reduction modulo $p$, and
$$
\operatorname{rank}_{\mathbb F_p}\overline R_p=
\begin{cases}
s(p)&\text{if }p^2\mid 2^{p-1}-1,\\
s(p)+2\lfloor p/6\rfloor&\text{otherwise}.
\end{cases}
$$

Granville and Soundararajan [3, Theorem 1] obtained a positive relative upper density conditional on an additive conjecture of Erdős. Bachmann [1] proved infinitude unconditionally using a determinant method originating in Matsusaka [2]. The gap between the constants $13$ and $27/2$ in [1, Section 4] already suggests a quantitative argument. Our aim is to exploit more primes in the determinant estimate. In dimension $n=2m$, the unit-scaling argument of [1] uses primes above $3n$. We first retain a principal square of side $\min(n,\lfloor p/2\rfloor)$ and then account for the remaining rows and columns. Allowing every dimension makes it possible to use any sufficiently large Wieferich prime as a cutoff. Nishibuchi [4, Section 3] employs related denominator choices and a cost of two in rank per restored index in the Fibonacci setting. Here the local scaling retains the exceptional indices in the base-2 problem, and the Fermat quotient determines the exact rank. 

Theorem 1 puts a lower bound on the cumulative proportion of primes that fail the congruence. It gives no estimate for arbitrary short intervals. Neither theorem implies the existence of another Wieferich prime.

## 2. Removing the poles

For $a\ge1$ put $I_a=\{2-a,4-a,\ldots,a\}$ and define
$$
D_k(a)=\sum_{i\in I_a}\left[
\left(\frac2{|2i-1|}\right)^k-
\left(\frac3{|3i-1|}\right)^k\right].
$$
Use the rational matrix
$$
K_{aa}=D_2(a),\qquad
K_{ab}=\frac{2a}{b^2-a^2}\big(D_1(a)-D_1(b)\big)\quad(a\ne b).
$$
For $p\ge7$ prime, let $S$ consist of the even integers in $(p/3,p/2)$. Its cardinality is $s(p)$. Index $R_p$ by all integers $1\le a,b<p/2$, and set
$$
(R_p)_{ab}=p^{[a\in S]+[b\in S]}K_{ab}.
$$
Call indices in $S$ exceptional. For ordinary indices define
$$
E_a(t)=\frac1{t+a}-\frac1{t-a},\qquad
O_a(t)=\frac1{t+a}+\frac1{t-a}\qquad(t\in S).
$$
In the field $\mathbb F_p$, let $H_a$ be the sum of $1/j$ over integers $p/3<j<p/2$ of the parity of $a$. Set $Q=(2^{p-1}-1)/p\pmod p$.

**Lemma 1.** Place ordinary indices first. Let $E,O$ have ordinary row indices and column set $S$. Then
$$
\overline R_p=
\begin{pmatrix}
EO^T+C&-3E\\
3O^T&-9I
\end{pmatrix},
\qquad
C_{ab}=\begin{cases}
-4a(H_a-H_b)/(b^2-a^2)&a\ne b,\\
0&a=b.
\end{cases}
$$

*Proof.* For $1\le a<p/2$, a denominator in $D_k(a)$ divisible by $p$ can occur only at $|3i-1|=p$. Exactly one of $(1+p)/3,(1-p)/3$ is integral, and it is even. The inequalities $-a<i\le a$ and the parity requirement place this index in $I_a$ exactly when $a\in S$. Thus for exceptional $a$, the residues of $pD_1(a)$ and $p^2D_2(a)$ are $-3$ and $-9$. 

For ordinary $a$, shifting the even summation variable by $\pm a$ gives, for $k=1,2$,
$$
\sum_{t\in S}\big((t+a)^{-k}-(-1)^k(t-a)^{-k}\big)
=D_k(a)+(1-(-1)^k)\!
\sum_{\substack{p/3<j<p/2\\j\equiv a\ (2)}}j^{-k}.
$$
In intermediate sums we take $0^{-1}=0$ in the field. For ordinary indices all denominators in the displayed identity are units. To see the cancellation, let $F(x)$ sum $j^{-k}$ over $0<j\le x$ with $j\equiv a\bmod 2$, extended to negative $x$ by the signed interval convention $F(y)-F(x)=\sum_{x<j\le y,\,j\equiv a\bmod 2} j^{-k}$ for $x<y$. The two shifted sums combine into the upper minus lower endpoint values of $F(x+a)-(-1)^k F(x-a)$. Removing $(1-(-1)^k)F(x)$ leaves the edge sum. At $x=\lfloor p/d\rfloor$, $d=2,3$, the edge sum uses $x-a<j\le x+a$ of parity $a$, with denominator $j$ above $x$ and $-j$ otherwise. If $x$ is even then $p=dx+1$ and $j=x+i$ with $i\in I_a$. If $x$ is odd then $p=d(x+1)-1$ and $j=x+1-i$ with $i\in I_a$. In both cases the signed denominator reduces to $|di-1|/d$. Subtract the lower edge from the upper edge to obtain the identity. For $k=2$ the summand equals $E_a(t)O_a(t)$. For $k=1$ and $a\ne b$ use
$$
\frac{2a}{b^2-a^2}\big(O_a(t)-O_b(t)\big)=E_a(t)O_b(t).
$$

For distinct indices $b^2-a^2$ is a unit. Multiplying by $p$ on the exceptional column alone gives $6a/(b^2-a^2)=-3E_a(b)$. Multiplying on the exceptional row alone gives $-6a/(b^2-a^2)=3O_b(a)$. With two exceptional indices the off-diagonal entries vanish after scaling, and the diagonal reduces to $-9$. $\square$

## 3. Retaining the Fermat quotient

**Lemma 2.** $H_{\rm odd}-H_{\rm even}=-Q$.

*Proof.* Write $h_m=\sum_{i=1}^m1/i$ in the field. For $1\le j<p$,
$\binom pj/p\equiv(-1)^{j-1}/j$ by the product formula. Summing to $\lfloor p/2\rfloor$ and using symmetry of the binomial coefficients gives
$$
h_{\lfloor p/2\rfloor}-h_{\lfloor p/4\rfloor}=Q.
$$
The sum of $\binom pj$ over positive multiples of three below $p$ is $(2^p-2)/3$. Indeed the cube-root filter yields $(2^p+1)/3$ before removal of $j=0$, since $p\equiv\pm1\pmod6$. Divide the integer sum by $p$ before reduction. At $j=3i$ the summand reduces to $(-1)^{i-1}/(3i)$, so multiplication by three gives
$$
h_{\lfloor p/3\rfloor}-h_{\lfloor p/6\rfloor}=2Q.
$$
Subtract the two identities. Twice the even contribution on the interval equals $h_{\lfloor p/4\rfloor}-h_{\lfloor p/6\rfloor}$, giving the claim. $\square$

*Proof of Theorem 2.* Eliminating $-9I$ leaves $C$ because $(-3E)(-9I)^{-1}(3O^T)=EO^T$. Hence the rank is $s(p)+\operatorname{rank}C$. When $Q=0$ the correction vanishes. Suppose $Q\ne0$. Among the ordinary indices there are $e=\lfloor p/6\rfloor$ even indices and $o=\lfloor p/2\rfloor-\lfloor p/4\rfloor\ge e$ odd indices. Ordering by parity makes the two diagonal blocks of $C$ zero. The other two blocks have entries $\pm4aQ/(b^2-a^2)$ with a constant choice of sign on each block. After removing nonzero row factors, any square submatrix of either block is a Cauchy matrix. The two lists of squares are disjoint and separately distinct since all indices lie strictly between zero and $p/2$. The interpolation argument in Lemma 5 shows that such a square submatrix is invertible. Thus both blocks have rank $e$. Their images lie in complementary coordinate spaces and can be attained independently, so their ranks add. Fermat's little theorem gives $Q=0$ exactly in the Wieferich case. $\square$

The entry $C_{12}=4Q/3$ already detects the congruence. The full rank formula measures the size of the drop. It concerns the local scaling on the entire half interval. When the dimension or scaling changes, the rank need not follow this formula.

## 4. The integral determinant

For $1\le a\le n$ let $M_a=n+a$ for odd $a$ and $M_a=\max(n+a,3a)$ for even $a$. Set $L_a=2\operatorname{lcm}(1,\ldots,M_a)$ and $A_n=(L_aK_{ab}L_b)_{a,b\le n}$.

**Lemma 3.** $A_n$ is integral. As $n$ tends to infinity through dimensions with nonzero determinant,
$$
\log|\det A_n|\le (13/4+o(1))n^2.
$$

*Proof.* Every denominator $|di-1|$ in $D_k(a)$ divides $L_a$. In the only potentially oversized case, $d=3$ and $a$ odd, the denominator is even and its half is at most $M_a$. This handles the diagonal. Off the diagonal, $2a/(b^2-a^2)=1/(b-a)-1/(b+a)$, and each denominator on the right divides both $L_a$ and $L_b$. This proves integrality term by term.

The bound $|K_{ab}|\le144n^2$ follows by bounding each fraction in $D_k$ by 3 before exponentiation and using $|b^2-a^2|\ge1$ off the diagonal. The determinant expansion for $K$ costs $O(n\log n)$ in the logarithm. By the prime number theorem in its lcm form, $\log L_a=M_a+o(n)$ uniformly. Moreover
$$
\sum_a M_a=\sum_{a=1}^n(n+a)+\sum_{\substack{a>n/2\\a\le n,\ a\text{ even}}}(2a-n)
=\left(\frac32+\frac18\right)n^2+O(n).
$$
The row and column factors contribute twice this sum, giving the estimate. $\square$

**Lemma 4.** For Wieferich $p\ge7$, let $u=\min(n,\lfloor p/2\rfloor)$ and $e_n(p)=\max(0,n-s(p)-2(n-u))$. Then
$$
p^{e_n(p)}\mid\det A_n,\qquad
\max(0,\min(11p-12n,12n-p))\le12e_n(p)+24.
$$

*Proof.* If $a\in S$ then $M_a\ge3a>p$, so the local factor $p$ divides $L_a$. The leading $u$-square of $A_n$ therefore reduces to a submatrix of $\overline R_p$ with additional row and column factors. Its rank is at most $s(p)$ by Theorem 2. Restoring each remaining row and column adds at most one apiece. A rank deficiency of $e$ modulo $p$ gives divisibility by $p^e$, by lifting elementary row operations with unit determinants modulo $p$ and extracting $p$ from each resulting zero row modulo $p$. For the inequality use $s(p)\le p/12+1$ and $2u\ge\min(2n,p)-1$. $\square$

**Lemma 5.** For every sufficiently large Wieferich prime $q$, taking $n=s(q)$ gives $\det A_n\ne0$.

*Proof.* We have $3n<q$, so all $L_a$ are units modulo $q$ and the indices $1,\ldots,n$ are ordinary. By Lemmas 1 and 2, the unscaled square reduces to $EO^T$ on these rows. Both factors are square of order $n$. After extracting nonzero row or column factors $-2a$ and $2t$, respectively, each has entries $1/(t^2-a^2)$. The two lists of squares are disjoint and separately distinct modulo $q$, as all indices lie in the lower half and $a\le n<q/3<t$. A row relation gives a rational function $\sum_a c_a/(X-a^2)$ vanishing at all $n$ values $t^2$. Clearing denominators leaves a polynomial of degree at most $n-1$, hence zero. Evaluation at the poles after clearing denominators gives $c_a=0$ for every $a$. Thus the determinant is nonzero modulo $q$. $\square$

## 5. From a weighted estimate to every cutoff

*Proof of Theorem 1.*
Write $c=10/11-\sqrt{13/22}$, fix $0<b<c/(1-\eta)<1$, and consider the assertion
$$
 b\pi(i)\le N(i)+B.
\tag{1}
$$
We will find a constant $B\ge0$ for which this holds for every integer $i\ge0$. At an odd non-Wieferich prime both counts increase by one. At a composite neither changes. It remains to establish the induction step at every sufficiently large Wieferich prime, with a threshold independent of $B$.

Let $q$ be such a prime, $n=s(q)=q/12+O(1)$, and define the following functions on $0\le t\le1$, using $x_+=\max(x,0)$.
$$
 w(t)=\bigl(\min(11t-1,1-t,r)\bigr)_+,\qquad
 g(t)=(1+r-11t)_+-(1-11t)_+ .
$$
Then $g$ decreases weakly from $r$ to zero and $0\le w\le r-g$. By the prime number theorem, for either function $f$ we have
$$
 q^{-2}\sum_{p\le q}q f(p/q)\log p\longrightarrow\int_0^1 f(t)\,dt.
$$
Indeed $q^{-1}\sum_{p\le q}(\log p)\delta_{p/q}$ converges on intervals to length. The width of $\{w>y\}$ for $0<y<r$ is $1-y-(1+y)/11$, since $r<5/6$. Integration gives
$$
 \int_0^1 w=\frac{10r}{11}-\frac{6r^2}{11}=rc+\frac{13}{48},
 \qquad \int_0^1 g=\frac{(1+r)^2-1}{22}=r\eta .
$$

Let $\chi(p)$ indicate an odd non-Wieferich prime. Assume (1) for every $i<q$. For these $i$,
$$
 S(i)=\sum_{p\le i}\big(b\log p-\chi(p)\log q\big)
 \le (b\pi(i)-N(i))\log q\le B\log q.
$$
Write $G_i=qg(i/q)$. Since $G_q=0$, finite summation by parts gives
$$
 \sum_{p\le q}G_p\big(b\log p-\chi(p)\log q\big)
 =\sum_{i=1}^{q-1}(G_i-G_{i+1})S(i)
 \le rqB\log q.
$$
In particular, this step uses no bound for $S(q)$.

For Wieferich $p\le q$, Lemma 4 and $|12n-q|\le12$ give $q w(p/q)\le12e_n(p)+36$ when $p\ge7$. Primes below 7 have zero weight for large $q$. On the non-Wieferich primes use $q w(p/q)\log p\le(rq-G_p)\log q$. By Lemma 5 the determinant is nonzero. Combining the estimates and using $\theta(q)=\sum_{p\le q}\log p$ yields
$$
 \begin{aligned}
 \sum_{p\le q}q\big(w(p/q)+b g(p/q)\big)\log p
 &\le12\log|\det A_n|+36\theta(q)\\
 &\quad + rq\big(N(q)+B\big)\log q.
 \end{aligned}
$$
By Lemma 3 the first two terms on the right are at most $(13/48+o(1))q^2$. If (1) fails at $q$, the last term is bounded above by $rqb\pi(q)\log q$. On division by $q^2$ we would have
$$
 rc+br\eta\le rb+o(1).
$$
But $c>b(1-\eta)$, and the error here is independent of $B$. Thus the step holds beyond some threshold $m\ge7$ depending only on $b$. Set $B=\pi(m)$ to cover every $i\le m$, and apply strong induction. Since $\pi(i)\to\infty$, division by $\pi(i)$ gives the lower limit at least $b$. Let $b$ increase to $c/(1-\eta)$.
$\square$

## 6. Formal verification

The accompanying Lean 4.36.0 project pins Mathlib and its dependencies. Theorem 1 is stated directly in terms of natural modular congruence and the standard prime-counting function in `Discount.lean`. The theorems `base_two_nonWieferich_refined` and `base_two_nonWieferich_sixteen` give the explicit bound and its strict comparison with $4/25$. The earlier `Check.lean` proves the weaker bound $c$. In `Converse.lean`, `Blocks.rankCriterion` proves the equivalence for any matrix satisfying the residue specification and `Blocks.rankWitness` supplies existence. In `ExactRank.lean`, `Blocks.exactRank` and `Blocks.exactRankWitness` establish Theorem 2. The formal lower bound on rank uses a minor containing all exceptional indices and, when $Q\ne0$, the first $e$ indices of each parity among the ordinary indices. Interchanging the parity groups of columns makes the correction block diagonal. For this minor the formal proof uses
$$
\begin{pmatrix} C+UV & -3U\\3V&-9I\end{pmatrix}
=\begin{pmatrix} C&U\\0&3I\end{pmatrix}
\begin{pmatrix}I&0\\V&-3I\end{pmatrix},
$$
where $U,V$ restrict $E,O^T$ to the chosen rows and columns. For the upper bound, deleting the ordinary even indices leaves rank at most $s(p)$, and restoring them costs at most $2e$. The parameter $r$ optimizes the earlier bound $c$. No optimality claim is made for the refined bound.

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for these theorems. This is evidence for the formal statements. The identification of the definitions with their intended mathematical meanings, the exposition, and any assessment of novelty remain open to independent review. Portions of the Lean development adapt Bachmann's code [5] under Apache 2.0. The archive includes the license and a file-by-file notice.

For a short check of Theorem 1, `Review/Claim.lean` defines the two density assertions using Mathlib alone. The file `Review/Match.lean` supplies their proofs from the project. The SHA-256 digest of `PROOF-SHA256SUMS`, listing the 21 proof modules and three build inputs, is

`38f15652831e285cad6de9b471f9b01b38ad03a6c5d324e43d1f3c2dce3dd213`

## References

1. H. Bachmann, [There are infinitely many non-Wolstenholme and non-Wieferich primes](https://arxiv.org/abs/2612.09531v1), 2026.
2. T. Matsusaka, [One of the numbers $Z_{\mathcal A}(3)$ and $Z_{\mathcal A}(5)$ is non-zero](https://arxiv.org/abs/2611.36287), 2026.
3. A. Granville and K. Soundararajan, [A binary additive problem of Erdős and the order of 2 mod p²](https://dms.umontreal.ca/~andrew/PDF/wieferich.pdf), Ramanujan Journal 2 (1998), 283–298.
4. Y. Nishibuchi, [Infinitude of non-Wall-Sun-Sun primes](https://arxiv.org/abs/2612.24870v1), 2026.
5. H. Bachmann, [NonWolstenholmeWieferichLean](https://github.com/henrik3141/NonWolstenholmeWieferichLean), Lean formalization.
