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

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 28 November 2026. Section 4.2, KdV, The complex case, Problem 12, first sentence, page 30. The first sentence of Problem 12 is posed as an open research question in this version.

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

## Source attribution

Authors: Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev

Location: Section 4.2, KdV, The complex case, Problem 12, first sentence, page 30

Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev posed the topology question in the first sentence of Problem 12, Section 4.2, page 30 of arXiv:2611.39065v1 (28 November 2026), as an open research problem.

Previous manuscript commit: `9a1e521badfe035467b735849e7bda578132f8b5`

## 中文题面

按第 12 题第一句的要求，对 KdV 动量映射 $\Phi=(h,f)$ 的奇异纤维作拓扑分类。对每个位于 $w^2-4z<0$ 上方的临界点 $p$，令 $v=\Phi(p)$，确定具有子空间拓扑的整个纤维 $\Phi^{-1}(v)$ 的同胚型。题目置于“复情形”一段，也描述该纤维在非实特征值区域内的部分。

要建立的具体分类如下。对实首一五次多项式 $c$，完整纤维及其在 $w^2-4z<0$ 上方的部分均同胚于两张 $\mathbb R^2$ 各取一点后粘合所得的空间。该空间可显式表示为
$$
(\mathbb R^2\times\{0\})\cup(\{0\}\times\mathbb R^2)\ \subseteq\ \mathbb R^2\times\mathbb R^2 .
$$
还需证明，在原文实区计算所取的五个互异实根条件下，这类临界点不存在。

## 中文来源说明

Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev。《可积系统、刘维尔叶状结构与 Nijenhuis 几何关系中的研究问题》。arXiv:2611.39065v1，2026 年 11 月 28 日。第 4.2 节 KdV，复区，第 12 题第一句，第 30 页。 该版本将第 12 题第一句列为开放研究问题。

## Mathematical value

Establishing the proposed classification would determine how the branches of a singular KdV level set meet, including across the discriminant boundary of the separation coordinates. It would also determine when the stated real-root condition excludes this type of critical point.

## 中文价值说明

建立题设的拓扑分类将确定 KdV 奇异水平集各分支如何相接，包括跨越分离坐标判别式边界的情形，并判定所述实根条件何时排除这类临界点。
