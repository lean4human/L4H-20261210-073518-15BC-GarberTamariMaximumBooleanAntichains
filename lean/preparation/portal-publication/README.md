# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The order of maximum Boolean antichains in the Tamari lattice

## Original statement

    Garber et al. ask in the first sentence of Question 6.2 which Catalan order describes the Boolean antichains of maximum cardinality in $T_{n+1}$. For every $n\ge 1$, show that the largest cardinality is $n$ and that the poset of these antichains, ordered by inclusion of their generated lower sets, is order-isomorphic to $T_n$.
    
    Determine the comparison with the other two Catalan families. Show that this poset is order-isomorphic to the noncrossing partitions of $[n]=\{1,\ldots,n\}$ under refinement exactly when $n\le 2$, and is order-isomorphic to the Dyck paths of semilength $n$ under pointwise prefix height exactly when $n\le 2$. Show also that it is order-isomorphic for every $n\ge 1$ to the Dyck paths of semilength $n$ with the Tamari order transported through Mathlib’s fixed-size bijection between Dyck words and binary trees. A prefix height is the number of up-steps minus the number of down-steps in that prefix.

## Source or original work

    Julien Garber, Lina S. Goltermann, Daniel Horiatakis, Dennis König and Tal Gottesman, Counting Boolean Antichains, arXiv:2608.27126v2 (2026), DOI 10.48550/arXiv.2608.27126. §6 (Perspectives), Question 6.2, first sentence, printed p. 22 and PDF p. 22.

## Definitions and assumptions

    Let $n\ge 1$ be an integer. Write $T_m$ for the Tamari lattice on the full parenthesizations of $m+1$ ordered letters, ordered by contextual right rotations $((xy)z)\mapsto(x(yz))$. A Boolean antichain $C$ in a finite lattice is a set of pairwise incomparable elements that excludes the greatest element and satisfies
    $$
    (\bigwedge S)\vee(\bigwedge S')=\bigwedge(S\cap S')
    $$
    for all $S,S'\subseteq C$. The empty meet is the greatest element. For two such families use $C\le D$ when $\downarrow C\subseteq\downarrow D$, where $\downarrow C=\{x:\exists c\in C,\ x\le c\}$.
