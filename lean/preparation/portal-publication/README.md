# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Integration limits for generalized Pauli channels with any number of mutually unbiased bases

## Original statement

    Determine explicit nested integration limits for the completely positive generalized Pauli channels for every admissible pair of dimension and basis count. In the eigenvalue coordinates of the paper, write $S(\lambda)=\sum_{i=1}^m w_i\lambda_i$. Complete positivity for the trace-preserving maps is equivalent to
    $$-\frac{1}{d-1}\le S(\lambda)\le 1+d\min_{1\le i\le m}\lambda_i.$$
    
    For each permutation $\pi$ of the coordinate labels, put $x_i=\lambda_{\pi(i)}$ and work on the part of the region with $x_1\le\cdots\le x_m$. Give a uniform construction of the bounds for each step $k$. After fixing any feasible earlier coordinates $x_1,\ldots,x_{k-1}$, the values of $x_k$ that extend to a point of this ordered region must be exactly the closed interval whose lower endpoint is the maximum of a finite nonempty list of affine functions of those earlier coordinates, and whose upper endpoint is the minimum of another such list. Here feasible means that some choice of the remaining coordinates satisfies the displayed condition and the specified order. At the first step the bounds are constants.

## Source or original work

    Katarzyna Siudzińska, Geometry of generalized Pauli channels, Physical Review A, volume 101, article 062323, 2020. The final paragraph of Section Five on page five of the second arXiv version asks for the integration regions for any number of mutually unbiased bases.

## Definitions and assumptions

    Let $d\ge 2$ and $1\le N\le d+1$ be integers. Assume that $\mathbb C^d$ admits $N$ mutually unbiased orthonormal bases. For any two distinct bases, every squared modulus of an inner product between a vector from the first and a vector from the second is $1/d$.
    
    For $N<d+1$ there are $m=N+1$ eigenvalue coordinates, with weights $w_i=1$ for $1\le i\le N$ and $w_{N+1}=d+1-N$. For $N=d+1$ use only the $m=d+1$ independent coordinates, each with weight $1$.
