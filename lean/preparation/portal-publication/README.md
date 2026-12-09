# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Calderon’s Conjecture 6.4 on rectangular congruences in inert imaginary quadratic orders

## Original statement

    In the ordered basis $(1,\omega)$ of $\mathcal O_\omega=\mathbb Z[\omega]$, define the rectangular coefficient by the following quotient in $\mathbb Q_p(\omega)$.
    
    $$
    R_\omega(A,B;C,D)=
    \frac{\displaystyle\prod_{n=0}^{C-1}\prod_{m=0}^{D-1}
    \bigl(A+B\omega-(n+m\omega)\bigr)}
    {\displaystyle\prod_{n=1}^{C}\prod_{m=1}^{D}(n+m\omega)}.
    $$
    
    For each admissible choice of parameters, put $R_k=R_\omega(p^kA,p^kB;p^kC,p^kD)$ for $k\ge 0$, and write $\mathcal O_{\omega,p}=\mathbb Z_p[\omega]$. Does $R_k$ belong to $\mathcal O_{\omega,p}$ for every $k\ge 0$, with
    
    $$R_k-R_{k-1}\in p^{3k}\mathcal O_{\omega,p}\qquad(k\ge 1)$$
    
    and does the sequence $(R_k)_{k\ge 0}$ converge in the $p$-adic topology of $\mathcal O_{\omega,p}$?

## Source or original work

    Kevin Calderon, Ljunggren–Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients, arXiv:2608.00347v1 (2026), DOI 10.48550/arXiv.2608.00347. §6.1, Conjecture 6.4, printed p. 20. See equations (6.1)–(6.3) on printed p. 18.

## Definitions and assumptions

    Let $\omega$ be an imaginary quadratic algebraic integer with $\omega^2-T\omega+N=0$, $T,N\in\mathbb Z$ and $\Delta=T^2-4N<0$. Let $p$ be a rational prime satisfying $p>5$, $p\nmid\Delta$ and $\left(\frac{\Delta}{p}\right)=-1$, where the symbol is the Legendre symbol. The coordinates $A,B,C,D$ are integers satisfying $A\ge C\ge 1$ and $B\ge D\ge 1$.
