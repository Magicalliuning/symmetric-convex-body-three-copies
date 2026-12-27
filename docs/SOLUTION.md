# 中心对称凸体均匀律的三拷贝零和耦合

**定理。** 设 $K=-K\subset\mathbb R^d$ 为紧凸体，内部非空，$d\ge1$。存在一个随机实矩阵 $M\in\mathbb R^{d\times3}$，使得对每个单位向量 $u\in\mathbb R^3$，$Mu$ 都在 $K$ 上均匀分布。特别地，取
\[
 u_1=(1,0,0),\qquad
 u_2=(-1/2,\sqrt3/2,0),\qquad
 u_3=(-1/2,-\sqrt3/2,0).
\]
$X_i=Mu_i$ 各自均匀且逐样本相加为零。它们的联合律就是 [GitHub main 正式题面](https://github.com/lefttosolve2/open-math-agents/blob/c578c6645fdc8dc185b607370344e78aa9421956/statements/finance-symmetric-body-three-copies.lean) 要求的概率测度。

下面给出直接证明。核心是在二维余坐标上得到一个概率和恒等式，再借三维球面每个投影均匀的性质恢复每个截面的正确权重。证明不依赖低维分类、未评审截面定理、数值证书或任何有待验证的几何猜想。

## 1. 平面圆周的概率和恒等式

此处概率和恒等式的容斥形式可由 [Mészáros–Postnikov 定理 1](https://arxiv.org/abs/0909.4547) 和 [Helmuth 推论 13](https://arxiv.org/abs/1605.09093) 的相关结果理解。下文直接用指数平均证明该恒等式，不主张这一引理的首创性。

固定实 $m\times d$ 矩阵 $A$，行向量 $a_j$ 非零、两两不平行，秩为 $d$。令 $\mathcal B$ 是所有由 $d$ 行组成、子矩阵 $A_I$ 可逆的指标集，内部按递增序。给定 $s\in(0,\infty)^m$，每个 $I\in\mathcal B$ 上取独立均匀相位 $\theta_i\in[0,2\pi)$，解唯一的复向量 $z\in\mathbb C^d$
\[
 a_i z=\sqrt{s_i}\,e^{\mathrm i\theta_i}\quad (i\in I).
\]
定义 $p_I(s)=\Pr\{|a_jz|^2\le s_j\text{ 对所有 }j\notin I\}$。则
\[
 \boxed{\ \sum_{I\in\mathcal B}p_I(s)=1\quad\text{对每个 }s\in(0,\infty)^m.\ } \tag{1}
\]

**证明。** 先让各 $s_j$ 独立服从速率 $\lambda_j>0$ 的指数分布，记 $\Lambda=\mathrm{diag}(\lambda_j)$，$Q=A^{\mathsf T}\Lambda A$，它正定。对 $i\in I$，复数 $\sqrt{s_i}e^{\mathrm i\theta_i}$ 关于平面面积的密度为 $\lambda_i e^{-\lambda_i|w|^2}/\pi$，这是极坐标换元。对 $j\notin I$，给定 $z$，剩余独立指数变量各以概率 $e^{-\lambda_j|a_jz|^2}$ 满足约束。将基上的复向量从 $w=A_I z$ 换为 $z$，实雅可比为 $|\det A_I|^2$，因为实部和虚部各进行一次同一线性变换。因此
\[
 \begin{aligned}
 \mathbb E_\lambda p_I(s)
 &=\frac{|\det A_I|^2\prod_{i\in I}\lambda_i}{\pi^d}
   \int_{\mathbb C^d}\exp\left(-\sum_j\lambda_j|a_jz|^2\right)\,dz\\
 &=\frac{|\det A_I|^2\prod_{i\in I}\lambda_i}{\det Q}.
 \end{aligned}
\]
第二行用了两次实高斯积分。Cauchy–Binet 公式用于 $\Lambda^{1/2}A$ 表明所有分子之和恰为 $\det Q$。故对所有速率向量，$H(s)=\sum_Ip_I(s)-1$ 的上述期望恒为零。

为免几乎处处的等式被误用在低维曲面上，以下把结论强化为逐点等式。取 $\lambda_j=k_j+1$，$k_j$ 为任意非负整数，除去常数 $\prod_j\lambda_j$ 再令 $t_j=e^{-s_j}$。得到
\[
 \int_{(0,1)^m} H(-\log t)\prod_j t_j^{k_j}\,dt=0 .
\]
$H$ 有界，立方体上多项式一致稠密于连续函数，所以上式对任意连续测试函数成立。

各 $p_I$ 在正正交象限连续。事实上若 $j\notin I$，$a_j A_I^{-1}$ 至少有两个非零系数，否则出现零行或平行行。因此固定正 $s$，$a_jz$ 是至少两个非零定长独立均匀相位向量之和。去掉其中一项，其余之和几乎必然非零（再条件化其中一项即可）。在其余相位给定且其和非零时，恰好 $|a_jz|^2=s_j$ 的相位至多两个。有限个约束的等号事件仍为零测。由有界收敛可知连续性。没有额外约束时概率恒为一。若 $H$ 在任一正内点非零，就能在对应开立方体内取同号邻域中的非负连续小帽函数，使积分非零。矛盾，(1) 得证。

## 2. 用球面把恒等式提升到多面体

先令
\[
 P=\{x\in\mathbb R^d: |a_jx|\le b_j,\ j=1,\ldots,m\},\qquad b_j>0 .
\]
每个有内点的原点中心对称有界多面体都能如此表示。可把平行约束归并为最窄的一条，有界性保证秩为 $d$。

对每个 $I\in\mathcal B$，独立取 $U_i$ 在单位球面 $S^2\subset\mathbb R^3$ 上均匀，解实矩阵
\[
  A_I M_I=(b_i U_i)_{i\in I}
\]
（右侧各向量写成行）。取事件 $E_I=\{\|a_jM_I\|_2\le b_j\text{ 对所有 }j\notin I\}$。在矩阵空间上定义有限正测度
\[
 \Xi(D)=\sum_{I\in\mathcal B}
 \frac{2^d\prod_{i\in I} b_i}{|\det A_I|}
 \Pr\{M_I\in D,\ E_I\}. \tag{2}
\]
这里保留事件的原始质量，未将每一项分别条件化归一。整个测度在任意右乘正交矩阵下不变，因为各行球面律和所有行范数约束都不变。

**第一列的边缘。** 可将球面均匀点写成
\[
 U_i=(T_i,\sqrt{1-T_i^2}\cos\theta_i,\sqrt{1-T_i^2}\sin\theta_i),
\]
其中 $T_i$ 均匀于 $[-1,1]$，$\theta_i$ 均匀于 $[0,2\pi)$，全部独立。这一参数化的球面面积元是 $dT\,d\theta$。先看 $M_I$ 的第一列 $x$。变换 $b_iT_i=a_i x$ 给它在平行多面体 $|a_i x|\le b_i\ (i\in I)$ 上的常密度
$|\det A_I|/(2^d\prod_{i\in I}b_i)$，恰抵消 (2) 的系数。

对 $x\in\operatorname{int}P$，令 $s_j(x)=b_j^2-(a_jx)^2>0$。把 $M_I$ 第二、三列合为复向量 $z$，则在固定第一列后，
\[
 a_i z=\sqrt{s_i(x)}e^{\mathrm i\theta_i}\ (i\in I),\qquad
 E_I\iff |a_jz|^2\le s_j(x)\ (j\notin I).
\]
于是第 $I$ 项在第一列的密度正是 $p_I(s(x))$。在 $P$ 外所有项都为零，因为所有行的范数约束蕴含第一分量的约束。边界在有限个超平面之并内，且每项原先的第一列边缘已绝对连续。故由 Fubini 和 (1)，任意有界 Borel 函数 $g$ 都满足
\[
 \int g(Me_1)\,d\Xi(M)
 =\int_{\operatorname{int}P}g(x)\sum_I p_I(s(x))\,dx
 =\int_P g(x)\,dx . \tag{3}
\]
特别地总质量为 $|P|>0$。将 $\Xi$ 除以 $|P|$ 即得概率测度。由右正交不变性，对每个单位向量 $u$，$Mu$ 与 $Me_1$ 同分布。多面体情形得证。

## 3. 极限与正式题面

对一般紧凸体 $K=-K$，由对称性、凸性及内点性，原点是内点。取单位球面稠密方向序列，先列入一组坐标基，依次加入支撑条带 $|a_j x|\le h_K(a_j)$，其中 $h_K(a)=\max_{x\in K}a x>0$。所得有界多面体 $P_n$ 递减到 $K$，因为支撑函数连续，外点可被严格分离。由体积从上连续，$|P_n|\to|K|>0$，归一化均匀律弱收敛到 $K$ 的均匀律。

由 (2) 所得矩阵的三列都在固定紧集 $P_1$ 内，故这些矩阵概率有弱收敛子列。取极限律。对每个固定单位向量 $u$，映射 $M\mapsto Mu$ 连续，因此该极限律在此映射下的推前恰为 $K$ 的均匀律。同一子列已在整个矩阵空间收敛，不需要对方向逐个另选子列。定理得证。

令 $\mu$ 为 $M\mapsto(Mu_1,Mu_2,Mu_3)$ 的推前，按 $\mathrm{Fin}\,3$ 编号。这是联合概率，三个边缘均为 $(\mathrm{volume}\ K)^{-1}\,\mathrm{volume}|_K$，而总和为 $M(u_1+u_2+u_3)=0$。这正给出 $d\ge5$ 的肯定答案。

## 范围与复核提示

本文是数学证明稿，尚未把整条证明在 Lean 中形式化。建议重点核对指数平均的雅可比平方、从几乎处处到处处的步骤、(2) 使用未归一的截断概率，以及全部单位向量共用同一极限律。此前离散与特殊族成果均非本证明的前提。未就结果的文献优先权作主张。
