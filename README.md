# Primes of multiplicity one in long consecutive products

For every natural number $k$ there is a threshold $n_0(k)$ such that for **every**
$n\ge n_0(k)$ and **every** positive integer $m$, the product

$$N=(m+1)(m+2)\cdots(m+n)$$

has at least $k$ distinct prime divisors $p$ with $p^2\nmid N$. In particular,
the number of such primes tends to infinity even if one chooses the starting
point separately for each length to minimize the count.

This is the uniform variant of [Erdős problem 137](https://www.erdosproblems.com/137).
The [Lean theorem](Erdos137Multiple/Solution.lean) has the exact signature of
[`Erdos137.erdos_137.variants.multiple_powerful_factors`](https://github.com/google-deepmind/formal-conjectures/blob/eef6dee9d889a551dba1d506a43599ff56dd5291/FormalConjectures/ErdosProblems/137.lean#L60-L64).
The interval is open on the left, as in [Erdős's product (5)](https://users.renyi.hu/~p_erdos/1982-08.pdf#page=3).
The problem website uses $m$ through $m+n$, a block of length $n+1$ with offset $m-1$.
Both estimates below also cover offset zero. Lean extracts a set of exactly $k$
witnesses, allowing the empty set when $k=0$.

**The main question remains open.** A positive integer is powerful if every
prime divisor occurs at least twice. Can *any* product of three or more
consecutive positive integers be powerful? The uniform theorem with $k=1$
excludes sufficiently long products. Finiteness at each shorter fixed length
still leaves possible exceptions. The [Erdős–Selfridge theorem](https://users.renyi.hu/~p_erdos/1975-46.pdf)
excludes perfect powers, a stronger property than being powerful.

## Why the threshold is uniform

Put $x=m+n$ and write $\operatorname{rad}(a)$ for the product of the distinct
prime factors of $a$. Suppose there are fewer than $k$ primes of exponent one.
The proof rules this out by different estimates on either side of $x^2=n^3$.

**When $x^2\ge n^3$**, let $T$ be the sum of $\log\operatorname{rad}(j)$ for
$m<j\le x$. A prime $p\le n$ divides at most $\lfloor n/p\rfloor+1$ entries,
and also at most $v_p(N)$ entries. For $p>n$ it divides at most one entry,
so its contribution to $2T$ is covered by $v_p(N)\log p$ unless it has
exponent one. Summing these bounds and using $\vartheta(n)\le n\log4$ gives
the [upper bound](Erdos137Multiple/Weights.lean)

$$2T\le n\log x+n\log n+n\log4+k\log x.$$

For the lower bound, [apply the effective Granville inequality](Erdos137Multiple/Granville.lean)
to the product of $X+i$ for $1\le i\le L$, homogenized to degree $L+1$ with
a simple root at infinity. For $a>0$ and $\varepsilon=1/4$ this gives

$$(L-5/4)\log a < \log\operatorname{rad}((a+1)\cdots(a+L))+C_L.$$

The radical of a product divides the product of the radicals. Summing over
[disjoint blocks of 12](Erdos137Multiple/Long.lean) therefore gives
$2T\ge\lfloor n/12\rfloor(21\log m-2|C_{12}|)$, rounding the doubled
coefficient $43/2$ down to $21$. Eventually $m\ge n$, so $\log m\ge\log x-\log2$.
Since $\log n\le(2/3)\log x$, the lower coefficient of $n\log x$ exceeds
the upper by $21/12-1-2/3=1/12$. This absorbs the fixed cost, the incomplete
block and $k\log x$ uniformly.

**When $x^2<n^3$**, the [binomial argument](Erdos137Multiple/Binomial.lean)
uses $r=\min(n,\lfloor x/2\rfloor)$ and $B=\binom{x}{r}$. Every prime
$p>r$ dividing $B$ occurs exactly once in $N$. Indeed $B$ divides the final
$r$ factors' product. If $r=n$ use $N=n!B$ and $x<p^2$. Otherwise $2p>x$,
so even $x!$ contains only one copy of $p$.

Set $A=\min(r,\lfloor x/3\rfloor)$. Primes $x/3<p\le r$ cancel from $B$
for large $r$ by `Nat.factorization_choose_of_lt_three_mul`. The remaining
small primes cost at most $A\log4$ in the log radical. For $x<5r/2$,
$A\le5r/6$, and $4^r<r\binom{2r}{r}$ together with $(5/4)^6<4$ leaves
a margin of $r\log(5/4)$. For $x\ge5r/2$ the same margin follows by
comparing factors to get $B\ge(5/4)^r\binom{2r}{r}$. Higher powers cost
at most $\psi(x)-\vartheta(x)\le2\sqrt{x}\log x$. Hence

$$r\log(5/4)<\log r+k\log x+2\sqrt{x}\log x.$$

This is impossible for large $n$ since $r\ge n/3$, $\sqrt{x}\le n^{3/4}$
and $\log x\le2\log n$. These estimates use no prime number theorem.

## Context and scope

[Steven Kearney reported another Lean proof of this same variant](https://github.com/google-deepmind/formal-conjectures/issues/10401)
before this release. His [project and credits](https://github.com/steven-khimba/open-math-agents/tree/31763a74fd88d05785bd99e615c20c8ce527e2ba/research/Erdos137)
describe an approach using OpenAI's abc obstruction and Left to Solve's
three-term and polynomial-height arguments. The proof here uses disjoint
12-term blocks and binomial cancellation. The projects share the problem
statement and rely on OpenAI mathematics through different dependencies.

[Shorey and Tijdeman](https://doi.org/10.1007/978-3-319-28203-9_27) survey
the arithmetic of blocks. See also the [discussion by Will Sawin and Scott Hughes](https://www.erdosproblems.com/forum/thread/137)
and [Hughes's Lean reductions](https://github.com/scottdhughes/erdos137/tree/3027d9add77a1f2b203977501987c7def955475d)
with radical hypotheses. [Venkat, Theorem 1.1](https://zenodo.org/records/24346871)
gives a sharper eventual minimum in terms of Ramanujan primes assuming abc.
Here the conclusion is divergence. The proof has no abc hypothesis.
It uses [the proved additive Granville bound](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7),
which depends on vendored OAI modules. [Granville's 1998 paper](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf)
provides historical context for the conditional theory. Priority is unknown.
We have not conducted an exhaustive literature search.

Two additional verified results are outside the [Comparator selection](comparator.json).

- [`Erdos137.fixed_length`](Erdos137Multiple/Solution.lean) gives finitely many
  powerful products for each fixed length $L\ge3$ since $L-5/4>L/2$.
- [`Erdos368.erdos_368.variants.tendsto`](Erdos137Multiple/Granville.lean)
  recovers the [classical limit attributed to Pólya](https://github.com/google-deepmind/formal-conjectures/blob/eef6dee9d889a551dba1d506a43599ff56dd5291/FormalConjectures/ErdosProblems/368.lean#L61-L63).
  The largest prime factor of $n(n+1)$ tends to infinity by the length-two
  estimate and Chebyshev's bound.

## Check the proof

With Lean 4.35.0 and the pinned dependencies, run

```sh
lake exe cache get
lake --wfail build
printf 'import Erdos137Multiple.Solution\nimport Erdos137Multiple.Audit\nrun_meta Erdos137Multiple.Audit.sweep\n' | lake env lean -DwarningAsError=true --stdin
```

The [audit](Erdos137Multiple/Audit.lean) checks proof bodies and traverses all
three results, allowing only `propext`, `Classical.choice` and `Quot.sound`.
The [challenge](Erdos137Multiple/Challenge.lean) isolates a private specification
axiom in a separate module. No proof imports it. The manual [GitHub workflow](.github/workflows/palomar-preflight.yml)
runs the full mechanical comparison for the uniform theorem.

Sigurd Høystad directed this work with AI assistance from Gemini Neon and
GPT 6.3 Astra. See [formalization.yaml](formalization.yaml) for sources and
contributions. The statement and companion definitions adapt work by The
Formal Conjectures Authors (2025–2026). [Apache-2.0](LICENSE).
