# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first ten thousand concurrence thresholds and Foltz’s finite check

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
