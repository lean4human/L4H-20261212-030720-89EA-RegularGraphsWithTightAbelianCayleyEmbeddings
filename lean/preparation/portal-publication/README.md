# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Regular graphs attaining the tight Erdős–Kelly bound in abelian Cayley hosts

## Original statement

    Classify the regular graphs that admit a proper tight induced embedding into a finite abelian Cayley graph. For an induced copy $U$ of $G$ in a host of order $N$ and degree $d$, put $W=\Gamma\setminus U$. Tightness means that $N>n$ and $(N-n)d=n(d-k)$, the equality case of the Erdős–Kelly counting bound. Equivalently, $(W,U)$ is an equitable partition with quotient matrix
    $$
    \begin{pmatrix}0&d\\d-k&k\end{pmatrix}.
    $$
    The entry in row $i$ and column $j$ counts the neighbours in part $j$ of each vertex in part $i$.
    
    At the witnessing host degree $d$, the equality forces the order to be the degree-based floor $\operatorname{EK}(G;d)$.
    
    Prove the following necessary and sufficient criterion. From the vertex and adjacency data of $G$, consider integers $N,d$ satisfying
    $$
    n<N<2n,\qquad k<d\le n,\qquad (N-n)d=n(d-k).
    $$
    For each such pair let $M=(\mathbb Z/N\mathbb Z)^V$, and let $e_v$ be the coordinate vector at $v$. For an additive subgroup $L\le M$ of index $N$, let $\delta_{uv}=(e_u-e_v)+L$ in $M/L$. The graph admits a proper tight embedding exactly when some such $N,d,L$ satisfy all of the following conditions.
    
    - For distinct vertices $u,v$, the class $\delta_{uv}$ is nonzero.
    - The classes $\delta_{uv}$ for ordered adjacent pairs form a set of size $d$.
    - The class of every ordered nonadjacent pair is outside that set.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs, arXiv preprint, version one, 28 November 2026. Section Eight, Problem Five. The graph conventions appear in Section Two and tightness is defined in Section Six.

## Definitions and assumptions

    Let $G=(V,E)$ be a finite connected simple $k$-regular graph on $n=|V|\ge 2$ vertices. A host is $\operatorname{Cay}(\Gamma,S)$ for a finite abelian group $\Gamma$ and a symmetric connection set $S=-S\subseteq \Gamma\setminus\{0\}$. Here $N=|\Gamma|$ and $d=|S|$. An induced embedding is an injection $\lambda\colon V\to\Gamma$ such that $u$ and $v$ are adjacent in $G$ exactly when $\lambda(u)-\lambda(v)\in S$, and $U=\lambda(V)$.
