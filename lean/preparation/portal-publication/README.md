# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Byrapuram et al.’s Conjecture 18 on the greatest Pell index dividing a partial sum

## Original statement

    For every integer $k\ge 0$,
    $$m_{4k+1}^P=m_{4k+2}^P=1.$$
    For every integer $k\ge 1$,
    $$m_{4k-1}^P=2k,\qquad m_{4k}^P=2k+1.$$

## Source or original work

    Nikhil Byrapuram et al., Fibonacci Partial Sums Tricks, arXiv:2409.01296v1 (2024). §4.5, p. 24, Conjecture 18. Page 23 defines the sequence, partial sums, and greatest-index question preceding Table 8.

## Definitions and assumptions

    The Pell numbers are defined by
    $$P_0=0,\qquad P_1=1,\qquad P_{n+2}=2P_{n+1}+P_n\quad(n\ge 0).$$
    For each positive integer $n$, put $S_n^P=\sum_{i=1}^n P_i$. Let $m_n^P$ be the greatest positive integer $j$ such that $P_j\mid S_n^P$. Each asserted value $m$ must satisfy $P_m\mid S_n^P$, and any positive index $j$ such that $P_j\mid S_n^P$ must satisfy $j\le m$.
