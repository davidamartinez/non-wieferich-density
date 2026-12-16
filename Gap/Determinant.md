# Why reversing the rank estimate stalls

Working calculation, separate from the Lean proofs. The conclusion applies to the particular matrix, normalization and first-order rank information of the [version 1 paper](../Paper/WieferichV1.pdf). It does not exclude other determinant arguments. Here $n$ denotes the matrix size, which need not equal a Mersenne exponent. All logarithms are natural.

## 1. How much divisibility would the known ranks force?

Assume that 1093 and 3511 are the only Wieferich primes. For every other prime $p\ge7$, the full locally scaled matrix has rank

$$
r_p=\lfloor p/4\rfloor+\lfloor p/6\rfloor.
$$

Put $u=\min(n,\lfloor p/2\rfloor)$. As in Lemma 4 of the paper, the leading square of side $u$ has rank at most $r_p$. Restoring both the missing rows and the missing columns increases that upper bound by at most $2(n-u)$. The resulting exponent of guaranteed determinant divisibility by $p$ is

$$
e_n(p)=\max(0,n-r_p-2(n-u)).
$$

At the two exceptional primes the formula for $r_p$ changes, which affects the weighted sum by at most $O(n)$. Up to a bounded rounding error per prime on the support, the ordinary exponent is $n f(p/n)$, where

$$
f(t)=\max(0,\min(7t/12-1,1-5t/12)).
$$

This tent has endpoints $12/7,12/5$ and height $1/6$ at $t=2$. By the prime number theorem the sum of $e_n(p)\log p$ is therefore

$$
\left(\frac12\left(\frac{12}{5}-\frac{12}{7}\right)\frac16+o(1)\right)n^2
=\left(\frac{2}{35}+o(1)\right)n^2.
$$

This is the size of the lower bound certified by this particular estimate, not the actual valuation sum. The cost in Lemma 3 is $(13/4+o(1))n^2$. The certified fraction is $8/455$, about 1.76 percent. Even granting a rank loss of all $n$ dimensions at *every* prime up to $3n$ yields only $(3+o(1))n^2$, by the prime number theorem. This last cap is for a single reduction per prime. Higher powers can contribute more.

## 2. Could the real determinant actually be much smaller?

In fact the leading constant $13/4$ is exact for this normalization. Here is a direct proof. Use $K,D_1,D_2,L_a$ as in Sections 2 and 4 of the paper, with $A_n=\operatorname{diag}(L_a)K\operatorname{diag}(L_a)$.

For odd $a$ retain the contribution from $i=1$ and bound the negative tails by their first terms plus integrals of the decreasing summands. This gives

$$
D_2(a)\ge\frac74-\sum_{j\ge1}\left((2j-2/3)^{-2}+(2j+2/3)^{-2}\right)
\ge\frac74-\left(\frac9{16}+\frac38+\frac9{64}+\frac3{16}\right)=\frac{31}{64}.
$$

For even $a$, the term at zero gives $-5$, and the remaining positive terms are bounded by $2\sum_{j\ge1}j^{-2}\le4$, giving $D_2(a)\le-1$.

For $x=a+1\ge2$, adding the endpoints $-a,a+2$ gives

$$
D_1(a)-D_1(a+2)=
\frac{7x/18}{(x^2-4/9)(x^2-1/4)}<\frac1{2x^3}.
$$

Indeed the two denominator factors are at least $8x^2/9$ and $15x^2/16$. For $b>a$ of the same parity the telescoped difference is positive and at most $1/(2x^3)+1/(8x^2)\le3/(8x^2)$, using the integral of $1/(2(x+2t)^3)$ for the tail.

In row $a$, smaller same-parity columns cost at most $(3/8)\sum_{b\ge1}(b+1)^{-2}\le9/32$ since $2a/(a^2-b^2)\le1$. For larger same-parity columns the sum of the coefficients $2a/((a+2j)^2-a^2)$ is half the harmonic sum through $a$, at most $a/2$. This part costs at most $3a/(16(a+1)^2)\le3/64$. The total off-diagonal row sum within each parity block is at most $21/64$.

Conjugate $K$ by the diagonal matrix with entries $\sqrt{a}$, taking its inverse on the left. The result is symmetric, and each diagonal parity block is similar to the corresponding original block. Gershgorin's theorem applied **before** conjugation therefore shows that, in parity order, the symmetric matrix has the form

$$
\begin{pmatrix}P&T\\T^t&-H\end{pmatrix},
\qquad P,H\succeq (5/32)I .
$$

Indeed the weaker margin is $(31-21)/64=5/32$. The Schur complement now gives

$$
|\det K|=\det P\,\det(H+T^t P^{-1}T)\ge(5/32)^n.
$$

The single-index case follows from the same diagonal estimate. The polynomial entry bound in Lemma 3 gives $\log|\det K|\le O(n\log n)$. The prime number theorem for the lcm factors and the sum of their cutoffs in Lemma 3 give $2\sum_{a\le n}\log L_a=(13/4+o(1))n^2$. Together these prove

$$
\log|\det A_n|=(13/4+o(1))n^2 .
$$

In particular the determinant is nonzero for every size, independently of any Wieferich cutoff. The size estimate cannot be improved at leading order by a better norm inequality for these same matrices.

## 3. What about larger primes?

For even $n$ and $p>3n$, the row scales are units and all indices ordinary. In the block identity of the paper, temporarily replace the Fermat quotient by an indeterminate $z$. The determinant of $EO^t+zC_0$ has degree $n$ in $z$. Indeed $C_0$ has zero same-parity blocks and two invertible opposite-parity blocks. After row scaling they are square Cauchy matrices on disjoint lists of distinct squares modulo $p$. Thus the leading coefficient is nonzero. Since $p-1>n$, at least one nonzero choice of $z$ leaves full rank.

This proves only a statement about the information supplied by a nonzero parameter in that decomposition. The actual Fermat quotient is fixed. It cannot be treated as independently adjustable across primes. An argument involving its specific values could evade this obstruction.

## 4. A second determinant experiment

Take the cyclic shift $S$ of size $m$. Then $\det(2I-S)=2^m-1$. Its integer cokernel is cyclic since each successive generator is twice the preceding one, with final relation $(2^m-1)e_1=0$. Conversely mapping the successive generators to powers of 2 modulo $2^m-1$ proves the claimed order. Consequently every prime divisor gives exactly one rank loss modulo $p$, even if it occurs with high multiplicity. Getting the Mersenne number itself as a determinant does not expose the corrected multiplicities through that rank alone.

These two attempts point to the same missing information. A useful next estimate would have to see higher powers of primes or exploit an arithmetic relation among the actual correction terms. No such estimate is proved here.

[Exact finite checks](determinant_check.py) verify diagonal margins through 48 and selected integer determinants, then compare the rank sum and the small-prime cap through size 100000. The last two columns in the second table of [the output](numerics.log) approach $2/35$ and $3$, respectively. These experiments are illustrative.

## 5. Retaining the value of the correction instead of its rank

Here is a further paper calculation. Put $M=2^m-1$, $g=\gcd(m,M)$, $N=M/g$ and $c=m/g$. For every prime $p\mid M$, the valuation identity in the Lean development shows that $p\mid N$ and $p\nmid c$. Write $Q_p=(2^{p-1}-1)/p$. Then

$$
N/p\equiv -cQ_p\pmod p.
$$

This also covers primes dividing the exponent. To see it, write $m=p^t h$ with $p\nmid h$. Compute $2^{m(p-1)}$ modulo $p^{t+2}$ in two ways. Expanding $(1+M)^{p-1}$ gives $1-M$ because $p^{t+1}\mid M$. Expanding $(1+pQ_p)^h$ first and then raising to the power $p$ a total of $t$ times gives $1+p^{t+1}hQ_p$. Each step uses $(1+p^j a)^p\equiv 1+p^{j+1}a\pmod{p^{j+2}}$ for odd $p$ and $j\ge1$. Divide the difference by $p^{t+1}$ and then by the unit $g/p^t$.

Let $F$ be the product of the squares of the known Wieferich primes dividing $M$, with empty product one. Put $U=N/F$. The known primes have exact multiplicity two in $N$ whenever present. For every $p\mid U$ with $Q_p\not\equiv0\pmod p$, let $b_p$ be the least nonnegative residue of $-F/(cQ_p)$ modulo $p$. For $U>1$ one has the exact test

$$
\left\{\sum_{p\mid U,\ p\nmid Q_p}\frac{b_p}{p}\right\}=\frac1U
\quad\Longleftrightarrow\quad
\text{no further Wieferich prime divides } M .
$$

Braces denote fractional part. Multiply the sum by $U$. At each included prime its own term gives 1 modulo that prime and all other terms give zero. When there are no omitted primes, $U$ is squarefree, so the resulting integer is 1 modulo $U$. If a prime is omitted, the integer is zero modulo that prime, ruling out 1 modulo $U$.

For $p\ge7$, the off-diagonal entry $C_{12}=4Q_p/3$ of the earlier Schur complement supplies the required residue. The relation constrains these entries jointly, but was derived by arithmetic identities. Computing the sum from a complete factorization would already reveal the exceptional primes. To get a new existence proof one would need a way to control the fractional part independently. [quotients.py](quotients.py) contains finite checks, including exponents divisible by primes under test.
