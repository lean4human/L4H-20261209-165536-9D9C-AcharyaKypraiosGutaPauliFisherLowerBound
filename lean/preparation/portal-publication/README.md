# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Acharya–Kypraios–Guţă conjecture on a uniform lower bound for Pauli Fisher information

## Original statement

    For a state $\rho$ of $n$ two-level ions, let $\bar I_\rho$ be the classical Fisher information averaged uniformly over all $3^n$ product Pauli settings, using the full joint outcome of each setting. For each fixed rank $r\ge 1$, is there a constant $c_r>0$ that works for every $n$, every rank-$r$ density matrix $\rho$, and every rank-$r$ tangent $v$ at that state, so that
    $$
    c_r\,\operatorname{Re}\operatorname{Tr}(v^2)\le \bar I_\rho(v)?
    $$
    Here $\bar I_\rho(v)$ is the quadratic form of the average Fisher information in the tangent direction $v$. In the paper’s local coordinates, a direction $w$ gives $v=\sum_a w_a\partial_a\rho$, with $\operatorname{Re}\operatorname{Tr}(v^2)=w^{\mathsf T}Gw$ and $\bar I_\rho(v)=w^{\mathsf T}\bar Iw$. The Rayleigh quotient of $G^{-1/2}\bar I G^{-1/2}$ gives the stated lower bound.

## Source or original work

    Anirudh Acharya, Theodore Kypraios and Mădălin Guţă, Statistically efficient tomography of low rank states with incomplete measurements, arXiv:1510.03229v2 (23 October 2015). Published in New Journal of Physics 18 (2016), 043018, doi:10.1088/1367-2630/18/4/043018. §4.1 “Pauli settings,” p. 11, first paragraph after Fig. 5, beginning “away from zero and for ranks”; the conjecture begins “While the full dependence” (Efficient-Ion-Tomography.tex, line 360). The measurement model and Fisher matrix are in §2, pp. 4–5, Eqs. (2)–(4).

## Definitions and assumptions

    Write $d=2^n$. A density matrix is a complex $d\times d$ positive semidefinite matrix of trace one. The tangent $v$ is the derivative at zero of a curve $\gamma\colon\mathbb R\to M_d(\mathbb C)$ with $\gamma(0)=\rho$ and with $\gamma(t)$ a rank-$r$ density matrix for every real $t$. Differentiability is required at zero.
    
    For $s\in\{X,Y,Z\}^n$ and $o\in\{+1,-1\}^n$, let $u_{s,o}$ be the tensor product of unit eigenvectors for the corresponding Pauli observables and eigenvalues. Write $p_A(o\mid s)=\operatorname{Re}\langle u_{s,o},A u_{s,o}\rangle$ for the real readout of a matrix $A$. Then
    $$
    \bar I_\rho(v)=3^{-n}\sum_{s\in\{X,Y,Z\}^n}\ \sum_{o\in\{+1,-1\}^n}
    \frac{p_v(o\mid s)^2}{p_\rho(o\mid s)}.
    $$
    The formalization assigns zero to a summand with $p_\rho(o\mid s)=0$. The paper’s local model in §2 assumes $r<d$. The formal target follows the fixed tangent formulation over all $n\in\mathbb N$, including $n=0$, with rank imposed by $\operatorname{rank}(\rho)=r$.
