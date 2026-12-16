# Reading De Koninck and Doyon against the two-prime hypothesis

[Original article, 2007](https://ac.inf.elte.hu/Vol_027_2007/doi/003_27.pdf). All references to numbering below are to the article. The historical open status of infinitude of the complement has since changed. See [Bachmann](https://arxiv.org/abs/2612.09531v1). These notes describe internal checks, without claiming external review.

### Lemmas 1–4 and Theorem 1

Lemma 1 concerns a prime **occurring exactly once**. Its converse for arbitrary exponents would be false, as $3^2\mid 2^6-1$. Lemma 2 accounts for precisely this problem by order lifting. Start with odd primes only. The proof can be shortened by applying lifting the exponent twice, as in the Lean code. Lemma 3 needs an inequality in place of its product equality, as detailed in [Extremum.md](Extremum.md). Lemma 4 then supplies the numerator gain from each activated prime.

The forward implication in Theorem 1 needs arbitrarily many exceptional primes to make its product grow without bound. Repeating a known prime does not work. Multiplying an already active exponent by that prime adds one copy in the numerator and one in the normalizing exponent. The reverse implication bounds the ratio under finiteness. Replacing the order-lifting divisibility in that direction by the exact gcd identity yields the extremal problem. Neither direction gives an independent lower bound exceeding the finite ceiling.

### Theorem 2

The order construction works because each fixed order gives only finitely many prime divisors. Taking $n=p-1$ instead makes the injection immediate and gives the quantitative consequence in the README. A large product of multiplicity-one factors agrees with the two-prime hypothesis.

### Lemmas 5–6 and Theorem 3

For $M=uv$ with $v$ the product of primes occurring exactly once and $u$ the remaining part, $\operatorname{rad}(M)\le v\sqrt u$. Equality is possible, so a weak comparison suffices in Lemma 5. Work with $n\ge2$ to avoid the logarithm of 1 in the denominator. The strict assumption on the index supplies the strict final bound.

For Lemma 6, put $Y=\lfloor\log_2 x\rfloor$. The sum of indices up to $Y$ in a density-one set is $Y^2/2+o(Y^2)$, since the omitted indices contribute at most $Y\,o(Y)$. Density one alone does not give a bounded remainder. Keeping base-2 logarithms throughout gives the needed $3/8$ bound for large $Y$ with slack. In the small-order range $a\le\delta Y$, the sum of base-2 logarithms of primes of order $a$ is at most $a$. The weighted total there is at most $\delta Y^2$. The remaining orders have weights at most $1/\delta$, yielding the logarithmic lower bound on the complement.

In fact the two-prime hypothesis forces the index $\log M_n/\log\operatorname{rad}(M_n)$ to tend to 1. The bound $R(n)\le C$ gives $\log M_n-\log\operatorname{rad}(M_n)\le\log(Cn)$. This confirms the premise of Theorem 3 with room to spare. Its conclusion is consistent with the hypothesis.

### Theorem 4

The Hall argument counts primes for which divisibility by the sixteenth power fails. Even a prime with multiplicity exactly two in the Fermat test belongs to that complement. Thus the conclusion cannot separate ordinary primes from the known pair. One can bypass the auxiliary discussion of abc entirely for this application. For $r\ge2$, failure of divisibility by $p^2$ implies failure by $p^r$. The previous lower density bound therefore supplies an unconditional lower bound on every such complement, including the ones treated in Theorems 3 and 4.

### A limitation of the period test

For a fixed positive integer $T$, the sequence $A$ has period $T$ exactly when every Wieferich order divides $T$. To see necessity, if one order $d$ does not divide $T$, compare $A(T)$ and $A(\operatorname{lcm}(T,d))$. All the original terms persist and the new term is positive. Sufficiency follows at once from the indicator expansion. The same comparison using sufficiently large multiples of $T$ coprime to $d/\gcd(d,T)$ as multipliers works for an eventual period. A finite set of exceptional primes thus always gives a periodic sequence. Infinitely many cannot have a common period, since $M_T$ has only finitely many prime factors. Consequently, disproving all periodicity would already prove infinitude. For a third prime only the baseline values need to be refuted.
