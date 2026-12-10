# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classification of attainable spectral angles for finite directed graphs

## Original statement

    For every graph $G$ under the assumptions below, characterize the whole set $\Theta(G)$ by a finite test on its directed edges. For $0<\theta<\pi$, let $q=q_N(\theta)$ be the least positive integer $d\le N$ for which $\sin(d\theta)=0$, with $q=N+1$ if no such integer exists.
    
    For each $q\in\{1,\ldots,N+1\}$, define $C_q(G)$ by the following coloring rule. Give each vertex either no color or one color $(a,k)$, where $a\in\{1,\ldots,N\}$ and $k\in\{0,\ldots,q-1\}$. At least one vertex must be colored. For every vertex $v$ colored $(a,k)$, at least one of these conditions must hold.
    
    - Some arc $u\to v$ comes from a vertex colored $(a,(k+1)\bmod q)$.
    - Two arcs $u\to v$ and $w\to v$ come from colored vertices whose colors differ.
    
    The test $C_q(G)$ holds when such a coloring exists. Prove the exact classification
    $$\Theta(G)=\{\theta\in(0,\pi): C_{q_N(\theta)}(G)\}.$$
    Thus, for a fixed graph, the $N+1$ finite coloring tests specify the entire set and decide membership for every prescribed angle.

## Source or original work

    Jonas Michel, Fearghal O’Donncha and Biswajit Basu, Spectral-Angle Realizability in Topology-Constrained Matrix Families, arXiv:2612.12926v1 (8 December 2026), DOI 10.48550/arXiv.2612.12926. §1 paragraph 3 and §2.1 following Definition 2.1 state the graph classification and membership problem. §6 paragraphs 4 and 7 describe the gap for general graph topologies.

## Definitions and assumptions

    Let $N\ge1$ and let $G=(V,E)$ be any directed graph on $V=\{1,\ldots,N\}$, with self-loops allowed. A real matrix $A$ is compatible with $G$ if $A_{vu}=0$ whenever $u\to v$ is absent. On each permitted arc the weight can be any real number, including zero. The same rule applies on the diagonal.
    
    Write $\sigma(A)$ for the complex spectrum. An angle $0<\theta<\pi$ belongs to $\Theta(G)$ if some compatible $A$ has an eigenvalue $r e^{\mathrm{i}\theta}$ for some $r>0$. Positive rescaling allows the equivalent choice $r=1$, or any prescribed $r>0$. The realizing matrix may depend on the graph, the angle and the chosen radius. The rest of the spectrum is unrestricted.
