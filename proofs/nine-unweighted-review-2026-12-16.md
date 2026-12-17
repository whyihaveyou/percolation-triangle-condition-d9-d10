# 九维非回退前缀、无权核与空间起点

2026 年 12 月 16 日。对应[九维主稿](nine-paired-2026-12-16.md)第 1 至 3 节及第 8 节的起点。`critical_claim=false`。

**引理。** 取 \(d=9,n=18,p_I=1/17,P=3/50,z=nP,L=13/10\)。令 \(D\) 为均匀最近邻核，\(s=\widehat D,g=1-s,t=\tau_p,a=t-\delta_0,f=\widehat t\)，积分取归一化 Haar 测度。在 \(p_I\le p\le P,\ p<p_c\) 上，若 \(gf\le L\)，则下述无权核和三次积分界成立。在 \(p=p_I\) 时它们无条件成立，且主稿第 1 节的五项空间输入同时成立。特别地，中间层的行和上界 \(\rho<0.227660\)。

## 1. 两种输入用同一前缀

每个已有入方向后，四步非回退续接中至少有一种绕方形返回原顶点。因此自避路径数的指数增长率至多为 \((17^4-1)^{1/4}<17\)，从而 \(p_I<p_c\)。令 \(B_j\) 为从原点出发的 \(j\) 步非回退计数核，\(G_1=\sum_{m\ge0}D^{*m},\ G_r=G_1^{*r}\)（\(1\le r\le4\)），\(\mathcal R_r=G_r(0)\)。由末步递推，
\[
 \sum_{j\ge0}u^j\widehat B_j=\frac{1-u^2}{1-nus+17u^2}.
\]
令 \(u\uparrow p_I\)。分母等于 \((1-u)(1-17u)+nu g\)，故可在 Fourier 侧用常数倍 \(g^{-1}\) 支配，空间侧单调收敛。自避开路并集界给出
\[
 t_{p_I}\le\sum_j p_I^j B_j=cG_1,\qquad c=16/17.                       \tag{1}
\]

置 \(H=\sum_{j=1}^{15}P^j B_j,\ H'=H-zD,\ Q=P^{16}B_{16}\)。将简单路按不足 16 步和至少 16 步分开。固定后一类的前 16 步，余路避开前缀边，删边后其概率至多为全图的连接概率。补入全部非回退前缀，得
\[
 a\le H+Q*t,\qquad \mathbb P_p(0\text{ 到 }x\text{ 有至少两步的简单开路})\le (H'+Q*t)(x).
\]
对 \(D^{*b}*(H_0+Q*t)^{*r}\)，\(H_0=H,H'\)，\(b=0,1,\ 1\le r\le4\)，纯短项逐点精确计算或用下述远区界。固定 \(i\ge1\)，含 \(i\) 个长前缀的项之和在任一终点至多为
\[
 \binom ri L^i\int |s^b\widehat H_0^{\,r-i}\widehat Q^{\,i}|\,g^{-i}. \tag{2}
\]
一般 \(p\) 用 \(0\le f\le L/g\)。正性来自各簇连接矩阵的半正定性。在起点先对展开后的非负空间卷积逐个用 (1) 替换 \(t\)，再对替换后的核作 Fourier 反演，所得系数为 \(c^i\le L^i\)。可先用 \(\sum_{m\ge0}\lambda^m D^{*m}\) 正则化 Green 核，再令 \(\lambda\uparrow1\)，因为 \(1+g^{-i}\) 对 \(i\le4\) 可积。此步无需从空间序推出 Fourier 点态序。

## 2. 空间起点和前缀表

令 \(W=(|\cdot|^2t)*t\)。对 \(F_\lambda=(1-\lambda s)^{-1}\)，由 \(\Delta s=-s\) 得 \(-3F_\lambda\Delta F_\lambda=F_\lambda^3-F_\lambda^2-\Delta(F_\lambda^2)\)。逆变换后在空间令 \(\lambda\uparrow1\)，由单调收敛及 (1) 得
\[
 W_{p_I}(x)\le U(x)=\frac{c^2}{3}\,[G_3(x)+(|x|^2-1)G_2(x)].          \tag{3}
\]
因 \(D*G_3=G_3-G_2\)，原点和单位点的右端同为 \(c^2(\mathcal R_3-\mathcal R_2)/3<0.113824\)。

由 Laplace 表示，\(G_r(x)\) 是 \(\prod_i I_{|x_i|}(u/9)\) 对 \(e^{-u}u^{r-1}du/(r-1)!\) 的积分。整数阶修正 Bessel 函数满足 \(I_j\ge I_{j+1}\) 及 \(I_{j-2}-I_j=2(j-1)I_{j-1}/v\)（自变量为 \(v\)），见[空间起点引理](seed-spatial-entry-2026-12-16.md)第 1 节，其证明与维数无关。故 \(G_r\) 随任一坐标绝对值增加而不增。若 \(x_i=j\ge2,\ x'=x-2e_i\)，则
\[
 G_3(x')-G_3(x)=9(j-1)G_2(x-e_i)\ge4(j-1)G_2(x).
\]
当 \(|x'|^2>1\) 时，由 \(|x|^2-|x'|^2=4(j-1)\) 得 \(U(x')\ge U(x)\)。故 \(|x|>1\) 只需检查 \((2),(3),(2,1)\) 和含 2 至 9 个 1 的向量。[前缀记录](../outputs/nine-prefix-2026-12-16.json)的 `seed` 给出这 11 类的最大上界小于 \(0.050895\)。这就严格满足五项空间输入。

记 \(d_j,e_j,r_j\) 分别控制 \(D*a^{*j}\) 在原点、单位点、一范数至少二处的值，\(b_j=\max(e_j,r_j)\)。[前缀程序](check-nine-prefix-2026-12-16.py)的 `W, Wr` 分别是 \(\widehat H,\widehat H'\)。对 \(D*H^{*j}\)，一范数 1 至 6 的 29 类用精确步数计数。由 (1) 的计数恒等式，\(H\le c(17P)^{15}G_1\)，且 \(D*G_j\le G_j\)，故远区纯短项至多为 \([c(17P)^{15}]^j G_j\)。逐坐标减小绝对值即可归入一范数 7 或 8 的 37 类。加上 (2) 后得到下表，显示值均向上取整，后续代入用归档有理数。

| 空间范围 | 取值字段 | \(j=1\) | \(j=2\) | \(j=3\) |
|---|---|---:|---:|---:|
| 原点 | `Dorigin` | 0.065413049 | 0.028387607 | 0.084756997 |
| 单位点 | `near['(1,)']` | 0.008718981 | 0.023259037 | 0.063724023 |
| 一范数至少二 | `near` 与 `green_far` 分列取最大 | 0.009026713 | 0.010856493 | 0.053162897 |

同法在一范数至少三处得 \(D*a\le f_1<0.002062188\)。原点的纯卷积及长路平方满足
\[
 \begin{aligned}
 (a^{*2}(0),a^{*3}(0),a^{*4}(0))&\le(Q_a,A_0,A_4)<(0.095157792,0.109381795,2.357046135),\\
 \|H'+Q*t\|_2^2&\le R_{\rm long}<0.018665608.
 \end{aligned}                                                       \tag{4}
\]
对应字段为 `qa, A0, A4, remote`。

## 3. 局部量与三次积分

记 \(\Delta(x)\) 为双连接概率，\(\Delta(0)=1\)。删去指定邻边后的绕行概率至多为 \((H'+Q*t)(e)\)。由对称性和 \((D*H)(0)\) 中显式的一步项 \(P\)，有 \(\epsilon_p\le\epsilon=d_1-P\)。故 \(\nu=t(e)=p+(1-p)\epsilon_p\le P+(1-P)\epsilon\le A_i\)。双连接若使用直接边，总质量至多 \(z\epsilon\)。其余情形有两条各至少两步的边不交简单路。按有序前缀对求和，每次至少计两次。删去两前缀的边后对尾路用 BK，补入所有前缀对，由 (4) 得
\[
 \sum_{x\ne0}\Delta(x)\le z\epsilon+R_{\rm long}/2\le m<0.015178897.
\]
另有 \(\Delta(e)\le p\epsilon_p+(1-p)\epsilon_p^2=\nu\epsilon_p\)，非零点 \(\Delta\le t^2\)。

由 \(a\le zD*t\) 及其与 \(a,a^{*2}\) 的卷积，在一范数至少二处有
\[
 a\le R_a=zr_1<A_i,\qquad a^{*2}\le R_b=z(r_1+r_2)<D_{aa}=d_2,\qquad a^{*3}\le z(r_2+r_3).
\]
展开 \(C=D*t*t\) 和 \(C*a\)，分别在零点和非零点取界，得
\[
 \begin{aligned}
 \|C\|_\infty&\le\max(2A_i+d_2,1/n+2b_1+b_2)\le C_s<0.158564139,\\
 \|C*a\|_\infty&\le\max(A_i+2d_2+d_3,b_1+2b_2+b_3)\le C_a<0.206620475.
 \end{aligned}
\]

[三次积分](triangle-third-2026-12-16.md)中的 \(J,I\) 均可先在正空间计算。由立方对称性 \((D^{*2}*t^{*3})(0)=(D*t^{*3})(e)\)，所以
\[
 \begin{aligned}
 J=\int f^3&=t^{*3}(0)\le 1+3Q_a+A_0<1.394855170,\\
 I=\int s^2f^3&\le 1/n+3b_1+3b_2+b_3<0.216136826,\\
 U_p=(D*t^{*3})(0)&\le 3A_i+3D_{aa}+d_3<0.365185.
 \end{aligned}                                                       \tag{5}
\]
抽出单点簇后 \(t-(1-p)^n\delta_0\) 仍正定，故 \(f\ge(1-p)^n\)。由 Plancherel，
\[
 L_3=\int|f-1|^3=a^{*3}(0)+2\int_{f<1}(1-f)^3
 \le A_0+2[1-(1-P)^n]Q_a<0.237212387.
\]
因此 \(I(JL_3^2)^{1/3}<0.092541\)。[三次积分程序](check-triangle-third-2026-12-16.py)取 `Dmax` 的三列作 \(b_j\)，用 `Dorigin` 第三列计算 \(U_p\)，把 \(I,J,L_3\) 的上界合成为 `energy`。起点只用了 (1) 至 (4) 及单点簇下界。

## 4. 桥与中间层

沿用[共同入口](event-bridge-2026-12-16.md)的正核。记 \(J_\triangle(k)=\sum_y\Gamma(0,k,y)\)，\(J_c(k)\) 限 \(y\ne k\)。置 \(M_0=1+m,B=2m+A_0,A=M_0+B\)。有 \(J_\triangle(0)\le M_0,J_c(0)\le m\)。当 \(k\ne0\) 时，分出 \(y=0,k\)，其余用 BK 得
\[
 J_\triangle(k)\le2\Delta(k)+a(k)a^{*2}(k),\qquad J_c(k)=J_\triangle(k)-\Delta(k).
\]
故 \(\sum_{k\ne0}J_\triangle(k),\sum J_c\le B\)。分单位点和远点得
\[
 \begin{aligned}
 \sup_{k\ne0}J_\triangle(k)/t(k)&\le\Phi=\max(2\epsilon+d_2,2R_a+R_b),\\
 \sup_{k\ne0}J_\triangle(k)&\le j_*=\max[A_i(2\epsilon+d_2),R_a(2R_a+R_b)],\\
 \sup J_c/t&\le j_c=\max(m,\epsilon+d_2,R_a+R_b).
 \end{aligned}
\]
还用到 \(\max[A_i(\epsilon+d_2),R_a(R_a+R_b)]\le m\)，所以 \(\sup J_c\le m\)。

令 \(b=D*t,\ \eta=np,\ D_2'=a^{*2}(e),\ Q'=a^{*2}(0)\)。由
\(G(x,k)=\eta t(k)[C(x-k)-t(x)b(k)-b(x)t(k)]\) 展开得
\[
 \begin{aligned}
 G(x,0)/\eta&=(D*a+D*a^{*2})(x)-\nu t(x),\\
 [G\mathbf1(x)-2G(x,0)]/\eta&=(D*a^{*2}+D*a^{*3})(x)-D_2't(x)-Q'b(x).
 \end{aligned}                                                       \tag{6}
\]
取正交单位格向量 \(e,e'\)。直接边及 16 条绕方形的三步路两两边不交，距离二的对角点有两条边不交最短路。因此
\[
 \nu\ge l=1-(1-p_I)(1-p_I^3)^{16},\quad t(e+e')\ge l_2=2p_I^2-p_I^4,\quad
 Q'\ge nl^2,\quad D_2'\ge d_L=2l(16l_2+p_I^2).
\]
最后一式保留卷积中一端为邻点、另一端为距离二的两种次序。原点处 (6) 的两行恰为 \(D_2'\) 和 \((D*a^{*3})(0)-\nu Q'\)。单位点用 \(b(e)\ge1/n\)，其余点舍去负项。故零列、非零列和、全行和依次至多为
\[
 \begin{aligned}
 g_0&=z\max(d_2,e_1+e_2-l^2,r_1+r_2),\\
 g_+&=g_0+z\max(d_3-nl^3,e_2+e_3-l d_L-l^2,r_2+r_3),\qquad \alpha=g_0+g_+.
 \end{aligned}
\]
上式中的 \(e_j\) 指表中单位点上界。

对 \(t(k)B_D(k,s)=1_{k\ne s}\sum_u a(u)\Gamma(u,k,s)\) 平移得 \(t(B_D\mathbf1)=a*J_c\)。对 \(t(k)B_E(k,s)=\sum_{u\ne k-s}\Box(0,k,u,u+s)\)，令 \(s=0\) 得 \(J_c(k)\)。交换两对顶点并平移 \(-u\) 给出加权对称性，故 \(B_E(0,s)=J_c(s)\)。若 \(k\ne0\)，对非零列用四路 BK，约去 \(t(k)\) 后求和，所得上界为 \(\sum_{u,s}t(u)a(s)a(k-u-s)=(a^{*2}+a^{*3})(k)\)。加回零列即得
\[
 B_E\mathbf1\le b_E=\max(B,\epsilon+2d_2+d_3,R_a+2R_b+z(r_2+r_3)).
\]
令 \(C_o=\max(e_1+2e_2+e_3,r_1+2r_2+r_3)\le C_a\)。由 \(C*a\le C_o+(C_a-C_o)\delta_0\)，
\(GB_D\mathbf1\le z(C*a*J_c)\le z[C_oB+(C_a-C_o)m]\)。于是对反射 \(R_0\)、连接层 \(M=G(I+B_D+B_E)R_0\)、末端 \(h=G(J_\triangle/t)\) 及回传 \(C_r\mathbf1\le h\)，有
\[
 \begin{aligned}
 M\mathbf1&\le q=\alpha(1+b_E)+z[C_oB+(C_a-C_o)m]<0.191638684,\\
 h&\le H_{\rm end}=M_0g_0+\Phi g_+<0.036020956,\\
 T\mathbf1&\le\rho=q+H_{\rm end}<0.227659639,\qquad T=M+C_r.
 \end{aligned}                                                       \tag{7}
\]

## 5. 后缀与自举顺序

以星号表示权 \(t\) 下的转置，即 \(t(x)K^*(x,y)=t(y)K(y,x)\)。\(G,B_D,B_E,R_0\) 各自加权对称且与反射交换，故 \(MG=GM^*\)。设 \(f_j=T^jh,\ u_0=J_\triangle/t\)，递推取
\[
 u_{j+1}=M^*u_j+H_{\rm end}\rho^j u_0.
\]
由 (7) 和 \(C_r\mathbf1\le h\)，归纳得 \(f_j\le H_{\rm end}\rho^j,\ f_j\le Gu_j\)。又 \(\sum tM^*u_j=\sum t u_j M\mathbf1\le q\sum t u_j\)，故 \(\sum t u_j\le A\rho^j\)。再用 \(G\mathbf1\le\alpha\) 及 \(G(x,k)\le zt(k)C(x-k)\)，得到
\[
 \sum t f_j\le\alpha A\rho^j,\qquad
 \sup_y\sum_x t(x-y)f_j(x)\le z(C_s+C_a)A\rho^j.
\]
后一式用 \(C*t=C+C*a\)。所有换序仅涉及非负项。

在 \(p_I\) 先用 (1) 至 (3) 建立空间输入和前缀界，再用 (4) 至 (7) 及后缀估计。在首枢轴递推、正测度覆盖和标量余量条件下，可应用[矩与方向配对](nine-moment-review-2026-12-16.md)的频率推论得到 \(gf\le1.299\)。对一般亚临界 \(p\) 则从联合自举假设出发，(2) 直接使用频率输入。若两项输出均严格改进，由紧亚临界区间上的指数衰减和逐点连续性，\(t\) 在 \(\ell^1(1+|x|^2)\) 中连续。各空间及频率上确界因而连续。联合假设成立的集合在 \([p_I,P]\cap[p_I,p_c)\) 中相对开闭，且包含起点。因此无权界在整个区间生效。

## 计算核对

[前缀程序](check-nine-prefix-2026-12-16.py)对 (2) 写 \(T(s)=E(s^2)+sO(s^2)\)。在 16 个等长子区间取 Bernstein 系数下界 \(-\eta_E,-\eta_O\le0\)，即有 \(|T|\le E+(1+s^2)O/2+2(\eta_E+\eta_O)\)。按 \(g=1-s\) 的幂合并系数，负幂按符号取 `J` 中 \(\mathcal R_j\) 的区间端点。取 \(K=65536\)，用[返回递推](weighted-prefix-output-2026-12-16.md)第 6 节改为九维，放大 \(10^{60}\) 后逐步向下取整，因递推行和至多 1，第 \(m\) 步误差至多 \(m\) 个单位。用 \(\binom{m+j-1}{j-1}\le(2K+4)^{j-1}\) 求和，累计误差至多为 \((2K+4)^{j+1}\) 个单位。[返回尾界](fourier-savings-2026-12-16.md)的一维因子在九维仍至多为 \(k^{-1/2}\)（\(k>256\)），故第 \(2K\) 步后的余项至多为
\[
 \frac{2K^{j-9/2}}{9/2-j}\prod_{i=1}^{j-1}\frac{2+i/K}{i},\quad 1\le j\le4.
\]
空间 Green 核精算到 166 步，偶步尾取原点剩余尾。奇步用相邻两偶步返回概率的平均，前一偶步的二项式系数比至多为 \((166+j)/167\)，须计入第 166 步，后一偶步的系数比至多为 1。

内存重跑与[归档](../outputs/nine-prefix-2026-12-16.json)逐字节一致。另用向上取整返回递推、阶乘生成函数、Bernstein 二分及 \(g\) 幂基积分独立核对了 17 项尾积分、66 行空间表和 11 个起点代表。由归档有理数重建的 38 个相关字段与[配对记录](../outputs/nine-paired-2026-12-16.json)一致。[配对程序](check-nine-paired-2026-12-16.py)在 (6) 中按定义精确计算 \(l,l_2,d_L\)，其输出 `vl, a2l, daal` 为向上取整的显示值，不能直接充当扣减下界。
