# An extremal version of the radical criterion

**Pencil-and-paper working note.** This argument has not been formalized in Lean. It neither finds nor proves the existence of another Wieferich prime. Notation follows the [supplement](README.md), except that the letters A and B in the original article have different meanings.

## Statement

For $n\ge1$ put

$$
R(n)=\frac{2^n-1}{n\,\operatorname{rad}(2^n-1)},\qquad
C=\frac{1093\cdot3511}{4}=959380.75.
$$

The radical is the product of the distinct prime factors. Theorem 1 of [De Koninck and Doyon, 2007, pp. 4–9](https://ac.inf.elte.hu/Vol_027_2007/doi/003_27.pdf) characterizes infinitude by an infinite upper limit of $R$. Here is a finite alternative.

- If there are only two Wieferich primes, $\max_n R(n)=\limsup_n R(n)=C$.
- If there is a third, $R(n)>24C=23025138$ for infinitely many $n$.

This gap concerns the maximum or upper limit. Individual values of $R$ can lie between the thresholds in the second case. There is no claim that 24 is optimal.

## Exact factorization

For odd primes $p$, put $d_p=\operatorname{ord}_p(2)$ and $e_p=v_p(2^{p-1}-1)-1$. Then $e_p\ge0$, with strict inequality precisely for Wieferich primes. Set $c(n)=n/\gcd(n,M_n)$. By the valuation identity in [Period.lean](Period.lean), whenever $p\mid M_n$ all copies of $p$ in $n$ are absorbed by the gcd. Consequently

$$
R(n)=\frac{1}{c(n)}\prod_{d_p\mid n}p^{e_p}.
$$

In particular $c(n)$ consists of the full power of 2 in $n$ together with the full powers of the odd primes $q\mid n$ for which $d_q\nmid n$.

The known orders have lcm $T=49140=4\cdot3^3\cdot5\cdot7\cdot13$. At the four odd prime factors the respective orders are $2,4,3,12$, all dividing $T$. Thus $c(T)=4$, and $c(T3^j)=4$ for every $j\ge0$. If only the known pair contributes, activating both requires $4\mid n$, and activating at most one yields $R(n)\le3511$. This proves the first assertion.

## The cheapest multiple of a prescribed exponent

Start with $m\ge1$. Repeatedly replace it by the lcm of its current value and all $d_q$ for odd primes $q$ dividing that value. Denote the terminal value by $L(m)$ and its power of 2 by $D(m)=2^{v_2(L(m))}$. The process terminates because every new prime in $d_q$ is smaller than $q$, and each possible order need be included only once. The result is the least multiple of $m$ closed under these order requirements, in the divisibility sense.

**Claim.** The minimum of $c(n)$ over positive multiples of $m$ is $D(m)$.

Indeed $c(L(m))=D(m)$. For any multiple $n$ of $m$, first suppose $D(m)\mid n$. Then the power of 2 in $n$ already gives the lower bound. Otherwise there is a chain of odd primes starting at a divisor of $m$, each next prime dividing the order of the preceding one, ending at a prime whose order is divisible by $D(m)$. Such a chain exists by tracing the first appearance of the maximum power of 2 in the lcm construction. Along this chain take the first $q$ with $d_q\nmid n$. It divides $n$ because all earlier orders divide $n$. The primes strictly decrease along the chain, and the final one is at least $D(m)+1$. Hence $c(n)\ge q>D(m)$.

In particular, for a finite nonempty set $S$ of Wieferich primes, take $m_S=\operatorname{lcm}_{p\in S}d_p$. The maximum of the expression for $R$ with the product restricted to $S$ is exactly

$$
\frac{\prod_{p\in S}p^{e_p}}{D(m_S)}.
$$

For a fixed nonempty active subset the minimum cost gives an upper bound of that form. Adding an omitted prime $p$ strictly increases the bound. Indeed closure of an lcm is the lcm of the closures, since the union of their prime supports introduces no further requirements. Thus the new denominator is the maximum of the old one and $D(d_p)\le p-1$, whereas the numerator increases by at least $p$. The empty active subset has bound 1. Taking $n=L(m_S)$ attains the claimed maximum, and if $S$ contains the known pair then multiplying this $n$ by arbitrary powers of 3 preserves the cost.

## Why a third prime gives a factor greater than 24

Let $p$ be another Wieferich prime. Direct modular checks for odd primes through 48 give $p>48$. Set $m=\operatorname{lcm}(T,d_p)$ and $D=D(m)$. We show $6D<p$.

For $D\le8$ this is immediate. Otherwise $D=2^k$ with $k\ge4$. Closure of $T$ contributes only 4, so some odd prime $q\le p$ in the chain starting at $p$ satisfies $D\mid d_q$. Then $q\equiv1\pmod8$, so 2 is a quadratic residue by the supplementary law for 2. Hence $d_q\mid(q-1)/2$. If $q\le6D$, the only possibilities are $q=2D+1$ and $q=4D+1$. In either case $2^{k+j}\equiv-1\pmod q$ for $j=1$ or $2$, respectively. This implies

$$
d_q\le2(k+2)<2^k=D,
$$

a contradiction. Therefore $p\ge q>6D$. At $n=L(m)3^j$ all three primes contribute, and no new prime divisor of the exponent appears when multiplying by powers of 3. Thus

$$
R(n)\ge\frac{1093\cdot3511\cdot p}{D}>24C.
$$

The construction depends on the unknown prime. An independent way to force $R(n)>C$ would prove existence. This argument supplies no such lower bound.

## A check on the original proof

In Lemma 3, equation (3), splitting the lcm into two groups gives the lcm of their lcms, which is at most their product. Equality with the product requires coprimality. The bound needed there survives. A shorter proof takes any $r$ distinct odd Wieferich primes $p_i$. Each order divides $p_i-1$, so their lcm divides the lcm of the $p_i-1$. The latter is at most $2\prod_i((p_i-1)/2)$, proving the desired strict product ratio. This also avoids the indexing issue in equation (5). The two known orders share a factor 13, though they belong to the same group in the paper and do not themselves refute its cross-group equality.
