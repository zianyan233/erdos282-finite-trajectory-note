# A finite alternating-numerator construction for the odd greedy algorithm

Yuanhongde Wang · Research note · 12 December 2026

## Statement

Given a positive remainder $x$, choose the least unused odd positive integer
$d$ with $1/d \le x$ and subtract $1/d$. For every **finite** word
of length $N$ over $R=\{59,241,317,499\}$, exactly one residue class of
nonnegative integers $u$ modulo $559^N$ realizes the specified word under the
return map below. For every $u$ in that class, the starting fraction

$$
x(u)=\frac{43}{3(86u+17)}
$$

has reduced numerators $43,26,43,\ldots,26,43$ through $2N$ actual greedy
subtractions. Different words prescribe different classes. The classification
concerns these return-map codes, not all possible ways of obtaining a given
numerator prefix.

## One block

Write $M=559=13\cdot43$, $d=2u+1$, $Y=86u+17=43d-26$, and
$Q=3u^2+3u+1$, so $3d^2+1=4Q$. At each of the four stated residues modulo
$M$, $Q$ is divisible by $M$. Put $k=Q/M$ on these branches.

The two greedy denominators are $3d$ and $e=3698k-3d$. Indeed,

$$
43(3d)=3Y+78,\qquad 26e=3Yd+43.
$$

Both choices are positive and odd. The excesses $78<2\cdot43$ and
$43<2\cdot26$ show that decreasing either candidate by two would violate
eligibility. The exact remainders are

$$
\frac{43}{3Y}-\frac1{3d}=\frac{26}{3Yd},\qquad
\frac{26}{3Yd}-\frac1e=\frac{43}{3Yde}.
$$

The initial denominator is coprime to 43 since $Y\equiv-26\pmod{43}$.
Also $d$ is a unit modulo 13 by $3d^2+1\equiv0\pmod{13}$ and
$Y\equiv43d\pmod{13}$, so the odd denominator $3Yd$ is coprime to 26.
Finally $de=1+86kY$, hence $Yde=Y(T(u))$ for

$$
T(u)=u+Y(u)^2 Q(u)/M.
$$

The last fraction is thus reduced and has exactly the starting form. Each
new remainder is strictly smaller than the unit just subtracted: $Y>26$ on
the four branches, and $3Yd>43$. Denominators therefore increase strictly,
so the distinct-denominator convention needs no extra exception.

## Why every finite code lifts

For a fixed $r\in R$, put $u=r+Mx$, $v=r+My$. Subtraction gives

$$
T(v)-T(u)=(y-x) S(u,v),\qquad
S(u,v)=M+Y(v)^2(3u+3v+3)+86(Y(u)+Y(v))Q(u).
$$

A code records $u,T(u),T^2(u),\ldots$ modulo $M$, stopping at the prescribed
word length. Modulo $M$, the four slopes $S(r,r)$ in the listed order are
$59,371,188,500$. Each is coprime to $M$. Thus for every $m\ge0$,

$$
T(r+Mx)\equiv T(r+My)\pmod{M^m}
\quad\Longleftrightarrow\quad
x\equiv y\pmod{M^m}.
$$

The induced map on this finite set of residue classes is injective and hence
surjective. For the empty word every input qualifies. If the suffix of length
$m$ requires one particular residue modulo $M^m$, its unique inverse on the
chosen first branch yields exactly one input class modulo $M^{m+1}$.
Induction proves the statement.

## What is not proved

This argument establishes **for every finite length there exists an input**.
An infinite sequence of compatible classes need not contain a single ordinary
nonnegative integer. In fact, two starting parameters with the same infinite
branch code agree modulo every power of $M$, hence are equal. Since $T(u)>u$
on these branches, an integer orbit staying in them forever could not have an
eventually periodic **branch code**. This does not exclude a nonperiodic
code, and it does not decide termination for general odd denominators.

## Context

- [Erdős Problem #282](https://www.erdosproblems.com/282) and the
  [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean)
  give the question; the latter explicitly removes each chosen denominator.
- J. Pihko, [Remarks on the “Greedy Odd” Egyptian Fraction Algorithm II](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf),
  *Fibonacci Quarterly* 48 (2010), Corollary 3.6, constructs long increasing
  numerator strings. The construction here keeps the same two numerators.
- Y. Yu, [A Modulo-Eight Law for Numerator-Pair Returns](https://zenodo.org/records/24765700)
  (2026 preprint), studies congruence restrictions on returning pairs. The
  square-cancellation special case does not apply here: the two reduction
  factors are 3 and 1.

This note makes no claim of priority. It concerns finite prefixes only.
