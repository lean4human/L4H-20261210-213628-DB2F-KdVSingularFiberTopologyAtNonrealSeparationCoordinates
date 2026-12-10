# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Topology of singular KdV fibers with nonreal separation coordinates

## Original statement

    Classify the topology of every singular fiber of the KdV momentum map $\Phi=(h,f)$ that contains a critical point lying over the region $w^2-4z<0$, as asked in the first sentence of Problem 12. Thus for each such point $p$ and its value $v=\Phi(p)$, determine the homeomorphism type of $\Phi^{-1}(v)$ with the subspace topology. Also describe its intersection with the nonreal-eigenvalue region, as the question appears under “The complex case.”
    
    The explicit classification to establish is that, for a real monic quintic $c$, both the full fiber and its part over $w^2-4z<0$ are homeomorphic to two copies of $\mathbb R^2$ joined at one point. An explicit model is
    $$
    (\mathbb R^2\times\{0\})\cup(\{0\}\times\mathbb R^2)\ \subseteq\ \mathbb R^2\times\mathbb R^2 .
    $$
    Under the five-distinct-real-root assumption of the real-case calculation, establish that no critical point of the specified kind occurs.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 28 November 2026. Section 4.2, KdV, The complex case, Problem 12, first sentence, page 30.

## Definitions and assumptions

    Work on the real cotangent bundle $T^*\mathbb R^2$ with coordinates $p=(w,z,p_w,p_z)$. Set
    $$
    M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad
    Q_{w,z}(\lambda)=\lambda^2+w\lambda+z,\qquad
    U=\{p:w^2-4z<0\}.
    $$
    On $U$ the roots of $Q_{w,z}$ are nonreal complex conjugates. The KdV case has $m(\lambda)=1$. Let $c\in\mathbb R[\lambda]$ be monic of degree five. Define the potentials by $c(M)=g_1 M+g_2 I$, equivalently by the remainder $c\bmod Q_{w,z}=g_1\lambda+g_2$. In the source sign convention,
    $$
    \begin{aligned}
    h_0&=\tfrac12(2p_wp_z+wp_z^2),&
    f_0&=\tfrac12(-p_w^2-2wp_wp_z+(z-w^2)p_z^2),\\
    h&=h_0+g_1,& f&=f_0-g_2 .
    \end{aligned}
    $$
    Put $\Phi(p)=(h(p),f(p))$ and, for $(E,J)\in\mathbb R^2$, $P_{E,J}(\lambda)=\lambda E-J-c(\lambda)$. The points referred to from Problem 11 are exactly the points $p\in U$ with $\operatorname{rank}d\Phi_p<2$. Each full common level is taken in $T^*\mathbb R^2$, with its portion over $U$ given by intersection with $U$.
    
    The real-case calculation assumes that $c$ has five distinct real roots. The complex-case paragraph specifies the condition on $w,z$ and leaves the transfer of that root hypothesis implicit. The classification gives the general real-quintic statement and explicitly includes the five-real-root case.
