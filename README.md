# The first ten thousand concurrence thresholds and Foltz’s finite check

## Original statement

For each integer $n\ge1$, set $$u=2n(n+1),\qquad x=\frac{u}{u+1},\qquad L=\log(2+\sqrt{3}).$$ For each integer $k\ge0$, put $$C_n(k)=\frac{2x^k}{1+x^{2k}}.$$ Let $a(n)$ be the least $k$ with $C_n(k)<1/2$.

For each index from one through ten thousand, the minimum equals the corresponding entry of Paolo Xausa’s table linked from A401168. All ten thousand values are encoded in the target.

The first 48 values, in order, are

$(6,17,33,54,80,112,149,191,238,291,349,412)$

$(481,554,633,718,807,902,1002,1107,1218,1334,1455,1582)$

$(1713,1850,1992,2140,2293,2451,2614,2783,2956,3136,3320,3510)$

$(3704,3905,4110,4321,4537,4758,4985,5216,5453,5696,5943,6196)$

For $n=1$ we have $x=4/5$, $0.5918\le C_1(5)<0.5919$ and $0.4905\le C_1(6)<0.4906$, with $a(1)=6$.

For every integer $1\le n\le 10^8$ the following identity holds. $$a(n)=\left\lfloor L\left(2n^2+2n+\tfrac12\right)\right\rfloor+1.$$

## Source or original work

Scott M. Foltz supplied the initial terms and example and reported the finite check through one hundred million. Paolo Xausa supplied the table of ten thousand values. Malcolm McBratney’s later unreviewed note reports a larger finite range.

## Definitions and assumptions

Use natural logarithms and positive square roots. The table begins with six and seventeen. Its remaining values are encoded by successive second differences.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A floor conjecture for the first drop in concurrence below one half

https://raw.githubusercontent.com/oeis/oeisdata/57bbd254e161585873f56950ff19ba6dc4aeb66c/seq/A401/A401168.seq

Paper 6b2b7d02ca2843b0b39962b8 / 7 / root

SHA-256: 4ebf4c3c78052f874a1afb4c1401996a64d6814434bdd91e90702685639c6b11

OEIS A401168, revision fourteen, lines two through five, eight, ten and twelve, printed terms, linked table, reported finite check and example, with offset on line twenty five

%S A401168 6,17,33,54,80,112,149,191,238,291,349,412,481,554,633,718,807,902,
%T A401168 1002,1107,1218,1334,1455,1582,1713,1850,1992,2140,2293,2451,2614,
%U A401168 2783,2956,3136,3320,3510,3704,3905,4110,4321,4537,4758,4985,5216,5453,5696,5943,6196
%N A401168 a(n) = least k such that 2*x^k/(1 + x^(2*k)) < 1/2, where x = u/(u+1) and u = 2*n*(n+1).
%C A401168 Physical meaning: one photon of the polarization Bell pair (|HH> + |VV>)/sqrt(2) passes through k glass faces at Brewster's angle, in glass of refractive index N = 1 + 1/n. Each face transmits all p-polarized light and the fraction (2*N/(N^2+1))^2 of s-polarized light, and 2*N/(N^2+1) = u/(u+1). The concurrence of the pair after k faces is 2*x^k/(1 + x^(2*k)), so a(n) is the least number of faces that brings the concurrence below 1/2.
%C A401168 The inequality is equivalent to x^k < 2 - sqrt(3); equality is impossible because 2 + sqrt(3) is irrational.
%H A401168 Paolo Xausa, <a href="/A401168/b401168.txt">Table of n, a(n) for n = 1..10000</a>
%F A401168 a(n) = floor(log(2+sqrt(3))/log(1+1/u)) + 1 with u = 2*n*(n+1).
%F A401168 Conjecture: a(n) = floor(log(2+sqrt(3))*(2*n^2 + 2*n + 1/2)) + 1; true for n <= 10^8.
%F A401168 a(n) ~ 2*log(2+sqrt(3))*n^2.
%e A401168 For n=1, x = 4/5; 2*x^5/(1+x^10) = 0.5918... and 2*x^6/(1+x^12) = 0.4905..., so a(1) = 6.
%t A401168 A401168[n_] := Ceiling[Log[1 + 1/(2*n*(n + 1)), 2 + Sqrt[3]]];
%t A401168 Array[A401168, 50] (* _Paolo Xausa_, Oct 27 2026 *)
%o A401168 (Python)
%o A401168 def a(n):
%o A401168     u = 2*n*(n+1)
%o A401168     def below(k): return 3*(u+1)**(2*k) < (2*(u+1)**k - u**k)**2
%o A401168     k = max(1, int(1.31695789692*(u+0.5)))
%o A401168     while k > 1 and below(k-1): k -= 1
%o A401168     while not below(k): k += 1
%o A401168     return k
%Y A401168 Cf. A001075, A046092.
%K A401168 nonn
%O A401168 1,1
