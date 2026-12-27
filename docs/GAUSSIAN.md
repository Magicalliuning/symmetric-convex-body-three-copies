# 更短的证明与显式平滑密度

本证明可独立阅读。与 SOLUTION.md 的球面构造一致，以下改用高斯函数的有限线性组合。它不需要球面条件分布、多元拉普拉斯变换唯一性或一般位置假设。

## 定理

设 $K=-K$ 是 $\mathbb R^d$ 中有内点的紧凸体。存在随机 $d\times3$ 矩阵 $M$，使任意 $u\in S^2$ 都有 $Mu\sim\mathrm{Unif}(K)$。取
$u_1=(1,0,0),u_2=(-1/2,\sqrt3/2,0),u_3=(-1/2,-\sqrt3/2,0)$ 即得所求联合概率，且零和逐点成立。

## 一、从有限高斯和提升

对实对称正定矩阵 $Q$，有
\[
 \int_{\mathbb R^d\times\mathbb R^d}
 \frac{\det Q}{\pi^d}\,
 e^{-(x^\top Qx+y^\top Qy+z^\top Qz)}\,dy\,dz=e^{-x^\top Qx}.
 \tag{1}
\]
这是两个相同的高斯积分。左边的被积函数只依赖 $MM^\top$，其中 $M=[x\ y\ z]$，故在右乘正交矩阵下不变。此提升对有限线性组合仍给出正确边缘，但要单独保证提升后的函数非负。

取 $\epsilon>0$，有限个实列向量 $v_j\in\mathbb R^d$，以及有限指数和
\[
 h_j(t)=\sum_{k} c_{jk} e^{-\lambda_{jk}t},\qquad
 \lambda_{jk}\ge0,\qquad h_j(t)>0,\qquad -h'_j(t)\ge0\quad(t\ge0).
\]
系数 $c_{jk}$ 可有负号。定义
\[
 f(x)=e^{-\epsilon |x|^2}\prod_j h_j((v_j^\top x)^2),\qquad
 s_j=v_j^\top MM^\top v_j .
\]
按乘法展开 $f$，每个高斯项的矩阵是 $Q=\epsilon I+\sum_j\lambda_{jk_j}v_jv_j^\top$，正定。逐项用 (1) 提升后相加，恰得
\[
 \boxed{\quad
 G(M)=\frac{e^{-\epsilon\operatorname{tr}(MM^\top)}}{\pi^d}
       \prod_j h_j(s_j)
       \det\!\left(\epsilon I+
          \sum_j\frac{-h'_j(s_j)}{h_j(s_j)}v_jv_j^\top\right) .
 \quad}\tag{2}
\]
理由是 $\det(B+t vv^\top)$ 对 $t$ 仿射。由行列式按列多线性，所有含两列或更多替换列的项都为零，这些列彼此成比例。因此行列式对各 $\lambda_j$ 分别仿射。对任一仿射函数 $P$，逐个变量用
\[
 \sum_k c_{jk}e^{-\lambda_{jk}s}P(\lambda_{jk})
 = h_j(s)\,P\!\left(\frac{-h'_j(s)}{h_j(s)}\right)
\]
即得 (2)，不需假设系数非负。式 (2) 的矩阵正定，故 $G$ 非负。它是绝对可积高斯函数的有限线性组合，第一列边缘恰为 $f(x)dx$。右正交不变性与 Lebesgue 测度的正交不变性给每个 $Mu$ 同一边缘。除以 $\int f$ 得一份概率耦合。

## 二、逼近任意支撑条带的交

令 $P=\{x: |v_j^\top x|\le1,\ 1\le j\le m\}$ 有界。对正整数 $n$ 取
\[
 h_n(t)=1-(1-e^{-nt})^{N_n},\qquad N_n=\lceil e^n\rceil .
\]
它是正的非增有限指数和，且不超过一。若 $0\le t<1$，则
$1-h_n(t)\le \exp(-N_n e^{-nt})\to0$。若 $t>1$，则
$h_n(t)\le N_n e^{-nt}\to0$。对固定 $\epsilon>0$，以同一个 $h_n$ 代入所有约束，$f_n$ 几乎处处收敛到 $e^{-\epsilon|x|^2}{\bf1}_P(x)$。零向量约束可丢弃，其他边界超平面零测。由高斯控制有 $L^1$ 收敛，总质量趋于正数。再令 $\epsilon\downarrow0$ 即得均匀律。

为使极限步骤明确，若一列矩阵概率在每个单位方向均给边缘 $\mu_l$ 而 $\mu_l\Rightarrow\mu$，则各列边缘一致紧，从而三列联合一致紧。取矩阵弱收敛子列，任意单位方向的投影连续，故同一个极限矩阵在每个方向均给 $\mu$。这分别适用于前面两次极限。最后，用递减的外接中心对称多面体逼近 $K$（取稠密方向支撑条带，先含坐标方向）。有界集内的体积从上连续给归一化均匀律收敛，同理获得定理。

## 三、用于 Lean 的简化

只要证明三个边缘存在即可。可把 (1) 的积分直接用于有界连续检验函数，不构造矩阵概率的弱极限。对任意有界连续 $F$ 满足在整个空间的所有零和三元组上 $\sum_i F(x_i)\ge0$，由 (2) 得 $\int F f\ge0$。用上述积分极限得 $\int_K F\ge0$。

此处全空间检验足够。若紧集 $K$ 上的连续检验 $F$ 在零和三元组上总和非负，可先选有界连续延拓，给定 $\eta>0$，由紧性，所有点都在 $K$ 的某个 $\delta$ 邻域内的零和三元组，其函数值总和至少 $-3\eta$。加上 $\eta+3\|F\|_\infty\min(1,\mathrm{dist}(x,K)/\delta)$ 后，全空间检验成立。限制回 $K$ 再令 $\eta\to0$。结合 FinanceDual.lean 的连续检验等价即可。此处属于形式化路线说明，前两节本身已经给出完整数学证明。
