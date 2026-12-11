# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Packing seven-domatic chromatic number of the two-way infinite path

## Original statement

    Determine the exact value of the packing seven-domatic chromatic number $\chi_{\rho,7}(P_\infty)$ of the two-way infinite path. The value to be established in this target is $\chi_{\rho,7}(P_\infty)=6$. Prove that a six-color palette is feasible and that every feasible palette has size at least six.

## Source or original work

    Boštjan Brešar, Jasmina Ferme, and Wenjie Hu, Partitioning an S-packing coloring into broadcast dominating sets, arXiv:2610.03477v1, 2 October 2026. Section Three, subsection Two, printed and PDF page fourteen, the last sentence of the paragraph immediately following the proof of Theorem Three dot Six. The seven-class case is the first of the cases left for future investigation.

## Definitions and assumptions

    The vertices of the two-way infinite path $P_\infty$ are all integers, with distance $d(u,v)=|u-v|$. For a positive integer $t$, let $Q_7(t)$ mean that there exist a coloring $f:\mathbb Z\to\{1,\ldots,t\}$ and a single partition $\mathbb Z=A_1\sqcup\cdots\sqcup A_7$ satisfying both conditions.
    
    1. For all distinct $u,v\in\mathbb Z$, if $f(u)=f(v)=j$, then $|u-v|>j$.
    2. For every $x\in\mathbb Z$ and every $i\in\{1,\ldots,7\}$ there is some $a\in A_i$ with $|x-a|\le f(a)$.
    
    Both the coloring and the partition may be arbitrary, including aperiodic choices. The invariant $\chi_{\rho,7}(P_\infty)$ is the least positive integer $t$ for which $Q_7(t)$ holds, with value $\infty$ if no such integer exists.
