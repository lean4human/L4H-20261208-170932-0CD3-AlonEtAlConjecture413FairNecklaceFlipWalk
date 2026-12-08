# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Alon–Grabarz–Grytczuk–Więcławska Conjecture 4.13 on fair necklace flip walks

## Original statement

    Prove or disprove that for every open necklace $N$ on $k$ colours with even multiplicities, the flip graph $G_{k+1}(N)$ contains a walk from some fair bisection $(A,B)$ to its complement $(B,A)$. A bead may change shares more than once along the walk.

## Source or original work

    Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk, and Marta Więcławska. Fair splitting of necklaces with valued beads. arXiv:2612.09956v1 (6 December 2026). Conjecture 4.13 in §4.7, p. 16.

## Definitions and assumptions

    Let $n,k$ be natural numbers and let the beads of an open necklace $N$ occupy the linearly ordered positions $1,\ldots,n$. Each position has one of $k$ colours, and the number of beads of each colour is even, with zero allowed. A fair bisection is an ordered partition $(A,B)$ in which both shares have the same number of beads of each colour. Its cuts are the gaps between consecutive positions assigned to different shares. For a nonnegative integer $r$, the vertices of $G_r(N)$ are the fair bisections with at most $r$ cuts. An edge exchanges two beads of the same colour that lie in opposite shares. For an empty necklace, a walk may have length zero.
