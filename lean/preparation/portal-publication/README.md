# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Yaqubi–Mirzavaziri Conjecture 6.2 on the exact common power of two for odd-part designated tuples

## Original statement

    For each integer $k\ge 1$, let $B_k(m)$ count the ordered $k$-tuples of partitions of total size $m$ in which every part is odd and one occurrence of each part size present in each component is designated. Prove that the largest power of two dividing all terms with integer $n\ge 0$ in the progression $B_k(4n+3)$ is
    
    $$
    \begin{cases}
    4, & k\equiv 1\pmod{8},\\
    8, & k\equiv 6\pmod{8},\\
    2^{v_2(B_k(3))}, & k\bmod 8\notin\{1,6\}.
    \end{cases}
    $$
    
    Here $v_2(a)$ is the exponent of $2$ in the positive integer $a$.

## Source or original work

    Daniel Yaqubi and Madjid Mirzavaziri, Partitions with designated summands: k-tuples and their congruences, arXiv:2611.05623v2 (28 November 2026), DOI 10.48550/arXiv.2611.05623. §6, Conjecture 6.2, printed p. 19. The count is defined in §2, Definition 2.1, printed p. 2.

## Definitions and assumptions

    Empty partitions are allowed. Marking different occurrences of the same size gives distinct objects. Total size is the sum of the component sizes. The first term is $B_k(3)$. The Lean statement quantifies over every nonnegative exponent $e$ and tests divisibility by $2^e$.
