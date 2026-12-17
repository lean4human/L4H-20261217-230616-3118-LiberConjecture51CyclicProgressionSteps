# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Liber’s Conjecture 5.1 on cyclic progression steps

## Original statement

    For every choice of positive integers $m,n,k$ with $m>n$ and $nk\ge 3$, is $D(mk,nk)=\{g\in\mathbb{Z}_{>0}:1\le g\le m,\ g\mid nk\}$?

## Source or original work

    Benjamin Liber, On the Independence Numbers of the Cyclic Van der Waerden Hypergraphs, arXiv:2509.07926v2 (2025). Conjecture 5.1 and its parameter conditions appear in Section 5, page 12. Section 1.1 defines the common difference and Section 1.3 defines the set of greatest common divisors.

## Definitions and assumptions

    A cyclic progression of length $\ell$ modulo $N$ is an $\ell$-element set of residues of the form $\{t+id\pmod N:0\le i<\ell\}$. Its common difference is the least positive integer $d<N/2$ giving that same set, with the base $t$ allowed to vary. The set $D(N,\ell)$ consists of the values $\gcd(d,\ell)$ obtained from these least common differences across all such sets.
