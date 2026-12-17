# 九维候选证明的中点矩、方向配对与频率界补证

2026 年 12 月 16 日。`critical_claim=false`。

**审查结论。** 在下述输入下，[九维主稿](nine-paired-2026-12-16.md)第 3 至 7 节的解析推导成立。第 4 节的跨层估计可以整段换用[后缀估计](suffix-third-2026-12-16.md)第 1 节。两种取法需分别传递到最终矩界。本文给出共同的证明，补全[第二套复核](nine-review-2026-12-16.md)第 1、2 节中涉及的位移、符号和极限步骤。最后直接对分数出口权重证明方差界。

**命题与输入。** 固定 \(d=9,\ n=2d,\ 1/17=p_I\le p\le P=3/50,\ p<p_c\)，置 \(\eta=np\le z=nP\)。沿用九维主稿第 1、2 节的记号、空间上界、无权核界及常数间的大小关系。假定[首枢轴递推](renewal-audit-2026-12-16.md)给出的有限阶等式、余项控制和末层出口限制，以及[正测度覆盖](event-bridge-2026-12-16.md)给出的逐终点、逐阶支配。则主稿的单层平方界 \(H_2,K\) 和普通、方向的两组矩上界成立。若第 5.1 节的 \(\kappa<1\)，还有主稿式 (2) 的逐点配对、式 (3) 的矩上界系统及 \((1-F)f=N\)。在第 6 节的标量条件下，\(gf\le y=1.299\)。这里把事件覆盖、无权估计及数值比较作为输入，不复核其证明或计算。所有涉及方向数的式子均取 \(n=18\)。

## 1. 同一正测度上的位移

令 \(t=\tau_p,\ f=\widehat t,\ a=t-\delta_0,\ w(x)=|x|^2t(x),\ W=w*t,\ b=D*t,\ C=D*t*t\)。\(D\) 是均匀最近邻核。\(\Gamma\) 和 \(\Box\) 分别为三边和四边的真实边不交连接概率，允许空路。用 \(x\) 表示输入差，\(k\) 表示桥后差，\(-s\) 表示连接层的输出差，\(R_0\) 表示取负。对桥的每个方向 \(e\) 和位置 \(\xi\)，保留权及位移
\[
 p\,t(k)t(\xi-e)t(x-k-\xi)\,1_{\xi+k\notin\{0,e\}},
 \qquad L=\xi+(k-x)/2.                                             \tag{4}
\]
求和得到主稿的 \(G(x,k)\)。令 \(\mathcal B=I+B_D+B_E\)，其中
\[
 \begin{aligned}
 t(k)B_D(k,s)&=1_{k\ne s}\sum_j a(j)\Gamma(j,k,s),\\
 t(k)B_E(k,s)&=\sum_{u\ne k-s}\Box(0,k,u,u+s).
 \end{aligned}                                                     \tag{5}
\]
在三支上给 \(L\) 分别加上 \(0,(s-k)/2,u+(s-k)/2\)。末端则乘 \(\Gamma(0,k,y)/t(k)\)，终点为 \(X=\xi+y\)，位移为 \(L+y-k/2=X-x/2\)。回传取同一末端权，限 \(X\ne0\)，输出差为 \(-X\)，位移改成 \((X-x)/2\)。因此
\[
 M=G\mathcal B R_0,\quad T=M+C_r,\quad J(k)=\sum_y\Gamma(0,k,y),\quad h=G(J/t).
\]
以 \(T_1,h_1\) 表示积分位移向量得到的核，以 \(T_2,h_2\) 表示积分位移长度平方得到的核。下标 1 的向量积分先于取范数。

**位移合成。** 由切尾、载点组成的状态取二者的中点。源加上从指定入口到初始中点的位移，各层依次加上中点增量，末端加上从最后中点到终点的位移，总和恰为终点减入口。因此可以先按终点使用正测度支配，再对全部终点乘总位移的长度平方求和。固定差状态序列后，由覆盖中各层核的乘积形式和平移不变性，每层的局部变量只受本层输入、输出差约束。对分离的两层，内积的积分即两向量积分的内积，中间插入未标记核。这一步在解除最终位置约束后使用。以下所有抵消均在上述完整放宽测度内进行。

写 \(f_j=T^jh\)。所需的无权输入为
\[
 T1\le\rho<1,\quad f_j\le H\rho^j,\quad f_j\le G u_j,\quad u_j\ge0,\quad
 \sum t u_j\le A\rho^j,\quad \sum t f_j\le\alpha A\rho^j,\quad
 \sup_y\sum_x t(x-y)f_j(x)\le\lambda A\rho^j.                       \tag{6}
\]
它们对反射后的后缀同样成立，反射也作用于 \(u_j\)。平方项可由 Tonelli 换序。对固定长度的链，下文逐个位置所得的有限平方积分保证所有内积绝对可积，因为 \(2|v\cdot v'|\le |v|^2+|v'|^2\)。这也给出了向量换序的依据。

## 2. 平方标记及同层交叉项

### 2.1 三角形、桥、末端与回传

记 \(w_\Delta(x)=|x|^2\Delta(x)\)，\(\Delta(0)=1\)。对双连接的无序首边对 \(e\ne e'\)，BK 后的平方和使用恒等式
\[
 \sum_x |x|^2t(x-e)t(x-e')=W(e-e')+(e\cdot e')(t*t)(e-e')\le v.
\]
这是将 \(x-e\) 关于 \((e'-e)/2\) 反射后展开得到的。故 \(\sum w_\Delta\le Q_\Delta=\binom n2P^2v\)。置 \(Q_N=W_1-l,\ Q_+=\max(Q_N,v)\)。有
\[
 \mathcal V(k)=\sum_y|y-k/2|^2a(y)a(k-y)
 =(w*a)(k)-|k|^2(a*a)(k)/4.                                       \tag{7}
\]
在原点 \(\mathcal V(0)=W(0)\le V_g\)。在非零点 \(w*a=W-w\le Q_+\)。单位点从 \(Q_N\) 扣 \(d_L/4\)。对角距二点分别扣 \(2l_2,l^2\)，轴距二点分别扣 \(4p_I^2,l^2\)，这是由 两类点的 \((a*a)(k)\) 下界 \(2l^2\) 和 \(l^2\) 及相应的 \(t(k)\) 下界得到的。再用 \(l\ge p_I\)。其余点用 \(r\)。故对非零点
\[
 \mathcal V(k)\le V_t=\max(Q_N-d_L/4,r,v-2l_2-p_I^2,v_2-5p_I^2).
\]
令 \(V(k),V^{\rm raw}(k)\) 为 \(\Gamma(0,k,y)\) 对 \(y\) 的中点平方矩和原点平方矩。分开 \(k=0\)、\(k\ne0\) 时的 \(y=0,k\)，全异点再用 BK，得到
\[
 V\le Q_\Delta\delta_0+w_\Delta/2+V_t a,\qquad
 V^{\rm raw}\le Q_\Delta\delta_0+w_\Delta+Q_+a.                     \tag{8}
\]
由 \(y\mapsto k-y\) 对称，三角形的中点向量积分为零。

令 \(S(x,k)\) 为 (4) 的平方积分除以 \(\eta t(k)\)。先恢复两个禁止点。取 \(m'=\xi-e,\ h'=x-k-e\)，则 \(L=m'-h'/2+e/2\)。权 \(t(m')t(h'-m')\) 关于 \(h'/2\) 对称，故未删时的值为 \((D*F_b)(x-k)\)，其中
\[
 F_b(y)=W(y)+(1-|y|^2)(t*t)(y)/4.
\]
按一范数 \(0,1,2,\ge3\) 依次用 \(V_g+(1+Q_a)/4,W_1,X_2,r\) 控制。这里
\[
 X_2=\max\{v-(2l_2+2l^2)/4,\ v_2-3(2p_I^2+l^2)/4\}.
\]
若 \(x=k=0\)，删去的平方平均恰为 \(t(e)\)。若 \(|x-k|=1\) 且一端为零，取 \(e=x-k,\xi=e\)，则 \(\xi+k\) 等于 \(e\) 或 0，删去至少 \(1/(4n)\)。一范数二和三的点分别至多有两个和三个更近的邻点。于是取
\[
 \begin{aligned}
 H_n&=[V_g+(1+Q_a)/4+(n-1)X_2]/n,\\
 h_b&=\max\{r+\max(2(W_1-r),3(X_2-r),0)/n,\ H_n-1/(4n)\},\\
 (b_0,b_d,b_n)&=((Q_N-h_b)_+,(W_1-h_b)_+,(H_n-h_b)_+),\qquad b'=b_d+nb_n,
 \end{aligned}
\]
便有
\[
 S(x,k)\le h_b+b_0 1_{x=k=0}+b_d1_{x=k\ne0}+b_n1_{x,k\ne0,\ |x-k|=1}. \tag{9}
\]
末端无混合项，故 \(h_2(x)=\eta\sum_k S(x,k)J(k)+G(V/t)(x)\)。由 (8)、(9) 和 \(a/t=1_{k\ne0}\)，
\[
 h_2\le H_2=z[M_0\max(Q_N,h_b)+Bh_b+b'j_*]+g_0Q_\Delta+z C_sQ_\Delta/2+g_+V_t.
\]
回传将 \(X-x\) 在 \(\xi+k\) 处分成两段。去掉限制后，第一段的平方积分为 \(\eta(D*W*J)(x)\)，第二段为 \(\eta(C*V^{\rm raw})(x)\)，后一式用了 \(y\mapsto k-y\)。分别以 \(zV_g A\) 和 \(z(2C_s Q_\Delta+C_aQ_+)\) 控制。Minkowski 给出
\[
 (C_r)_2 1\le K_2=\tfrac14\big(\sqrt{zV_g A}+\sqrt{z(2C_sQ_\Delta+C_aQ_+)}\big)^2.
\]

### 2.2 四边反射和桥平方的三种取法

固定 \(x,e,\xi,k,s\)，写 \(r'=k-s\)。四边的连接对为 \((0,k),(0,u),(k,u+s),(u,u+s)\)。关于 \(k/2\) 的反射把它们重排为参数 \(r'-u\) 的四对，保持边不交性，也保持重合端点的要求。内部位移 \(u-r'/2\) 反号。去掉 \(u=r'\) 后，除 \(r'\ne0\) 时的 \(u=0\) 外，所有项仍配对，任一不动点位移为零。桥位移、输出差 \(-s\) 和只依赖该差的后缀均未改变。定义剩余核
\[
 t(k)B_{E0}(k,s)=1_{k\ne s}\Gamma(0,k,s).
\]
所以涉及一次内部位移的第三类积分只需保留 \(B_{E0}\)，内部平方仍用全部 \(B_E\)。合并第二类和剩余项，乘回 \(t(k)\) 后的内部向量恰为
\[
 \frac{s-k}{2}\sum_j t(j)\Gamma(j,k,s).                              \tag{10}
\]
在 \(k=s\) 右边自动为零。此式中 \(j=0\) 的系数来自 \(B_{E0}\)。

以下统一计算桥平方。设 \(c_0,c_1\ge0\)。若非负核 \(D'\) 在权 \(t\) 下对称且 \(t(D'1)\le c_0t+c_1(a*J_c)\)，则在 \(GD'R_0\) 上只标记 \(|L|^2\)，接 \(f_j\) 后上界为 \(\mathcal P(c_0,c_1)\rho^j\)，其中
\[
 \mathcal P(c_0,c_1)=z\{h_b(c_0\alpha+c_1 B\lambda)A
 + b'(c_0+c_1 B)A_i H + b_0(c_0+c_1 B A_i)H\}.                    \tag{11}
\]
事实上，(9) 的常数项用 \(\sum tD'R_0f_j=\sum t(D'1)R_0f_j\) 和 (6)。例外项用 \(a*J_c\le A_i B\) 及 \(t(k)\le A_i\) 于非零点。由 (5)，\(B_D\) 的对称性来自交换三角顶点，\(B_E\) 的对称性来自平移 \(-u\) 后交换两对顶点并取新参数 \(-u\)。\(B_{E0}\) 的加权行和为 \(J_c\le j_c t\)。因此分别取 \(D'=\mathcal B,B_D,B_{E0}\) 得到
\[
 B_g=\mathcal P(1+b_E,1),\quad B_D'=\mathcal P(0,1),\quad B_E'=\mathcal P(j_c,0).
\]

### 2.3 两个桥之间的内部平方

对内部平方，(6) 允许在右边接一座桥。左桥消去 (5) 的分母，右桥把 \(t(y)u_j(-y)\) 留给最后求和。具体地，若 \(D'_2\) 按内部位移的平方标记，则只需一致于 \(x,y\) 控制
\[
 z^2\sum_{k,s}C(x-k)\,[t(k)D'_2(k,s)]\,C(s-y).                     \tag{12}
\]
这是因为 \(G(x,k)\le z C(x-k)t(k)\) 且 \(R_0G=GR_0\)。若 (12) 至多为 \(o\)，原积分便至多为 \(o A\rho^j\)。

对第二类，先提出 \(z^2/4\)。当 \(j'=k\) 或 \(j'=s\) 时，(5) 中的三角形是双连接。两种情形不交，各用一个 \(C_s\)、一个 \(C_a\) 和 \(\sum w_\Delta\le Q_\Delta\)。全异点用 BK 后需估计
\[
 \sum_{k,s,j'} C(x-k)C(s-y)a(j')a(k-j')a(s-j')w(k-s).
\]
用 \(2uv\le u^2+v^2\) 分开两个 \(C\)。保留左平方时，先对 \(s\) 求和得 \((w*a)(k-j')\le Q_+\)，因为 \(a(k-j')\) 排除零差。另半项对称。故上界为 \(Q_+\|C\|_3^2\|a*a\|_3\)。记归一化环面上的 \(I_3=\int \widehat D^{\,2} f^3,\ J_3=\int f^3,\ L_3=\int|f-1|^3\)。由 Hausdorff–Young 与 Hölder，
\[
 \|C\|_3^2\le\left(\int|\widehat D|^{3/2} f^3\right)^{4/3}\le I_3J_3^{1/3},
 \qquad \|a*a\|_3\le L_3^{2/3}.
\]
每个簇的连接矩阵半正定。抽出单点簇的对角贡献后，卷积核 \(t-(1-p)^n\delta_0\) 仍正定，故 \(f\ge(1-p)^n\)。于是 \(L_3=a^{*3}(0)+2\int_{f<1}(1-f)^3\le A_0+2[1-(1-P)^n]Q_a\)，可取[三次积分公式](triangle-third-2026-12-16.md)的
\[
 o_D=\tfrac{z^2}{4}\{Q_+ I_3(J_3L_3^2)^{1/3}+2C_s C_aQ_\Delta\}.
\]
此处 \(I_3,J_3\) 也可直接用正空间卷积 \((D^{*2}*t^{*3})(0),t^{*3}(0)\) 控制。

对第三类始终有 \(k-s-u\ne0\)。下表给出 (12) 除以 \(z^2\) 后的各项上界。仅按三个变量是否为零分类，未假定四个顶点全异。

| 零变量 | 求和时使用的平方量 | 上界 |
|---|---|---|
| 无 | \(a(k)a(s)\mathcal V(k-s)\) | \(V_t C_a^2+(V_g-V_t)C_s^2Q_a\) |
| 仅 \(k\) | \(a(s)\mathcal V(-s)\) | \(C_s C_a V_t\) |
| 仅 \(s\) | \(a(k)\mathcal V(k)\) | \(C_s C_a V_t\) |
| 仅 \(u\) | \(a(k)a(s)w(k-s)/4\) | \(C_s C_a Q_+/4\) |
| \(k,s\) | \(w_\Delta(u)\) | \(C_s^2 Q_\Delta\) |
| \(u,s\) 或 \(u,k\) | \(w_\Delta(k)/4\) 或 \(w_\Delta(s)/4\) | 各 \(C_s^2Q_\Delta/4\) |

第一行中四条要求的边向量皆非零，即使两条对角线之一退化，四路 BK 仍适用。先对 \(u\) 求和用 (7)，对 \(k=s\) 加上 \((V_g-V_t)\sum a^2\) 的修正并以 \(C_s^2\) 控制两个外因子。第四行先放宽右边的 \(C\) 再对 \(s\) 求和，用 \((w*a)(k)\le Q_+\)。全零已排除。于是
\[
 \begin{aligned}
 o_E&=z^2[V_t C_a^2+(V_g-V_t)C_s^2Q_a+C_s C_a(2V_t+Q_+/4)+3C_s^2Q_\Delta/2],\\
 o_{E0}&=z^2[C_s C_a Q_+/4+C_s^2Q_\Delta/2].
 \end{aligned}
\]
第二式只取表中 \(u=0\) 的各行。

在第二类和第三类剩余部分各自的正测度上，连同同一后缀 \(f_j\) 用 Cauchy–Schwarz。由 (10) 的反射抵消及 (11)、(12)，得到
\[
 \|T_2 f_j\|_\infty\le K\rho^j,\qquad
 K=B_g+A(o_D+o_E)+K_2H+2\sqrt{B_D'o_D A}+2\sqrt{B_E'o_{E0}A}.      \tag{13}
\]
回传是另一个求和分支，只贡献 \(K_2H\)。

## 3. 向量积分和不同层的乘积

### 3.1 两个禁止点与末端抵消

写 \(d_1q'(x)=n^{-1}\sum_e e\,q'(x-e)\)，\(u(x)=xt(x)\)，\(u_1=D*u=xb-d_1t\)。桥位移中 \(e/2\) 经全部连接分支后的向量行范数至多为 \(q/2\)。剩余位移在未删时的积分为零。在 \(\xi=-k,e-k\) 两处，其相反数和两点权分别为
\[
 ((k+x+e)/2,\ t(k+e)t(x)),\qquad ((k+x-e)/2,\ t(k)t(x-e)).
\]
利用 \(n^{-1}\sum_e e\,t(k+e)=-d_1t(k)\)，删点后的剩余向量为
\[
 \frac{\eta}{2}t(k)\{u(x)b(k)+t(x)u_1(k)+u_1(x)t(k)+b(x)u(k)\}.       \tag{14}
\]
令 \(r_0=t(\mathcal B1)\le(1+b_E)t+a*J_c\)，\(T_m=\sqrt{1+Q_a}\)，\(C_b=\sqrt{1/n+2e_1+e_2}\)，\(U_i=\max(A_i,v/\sqrt2)\)，\(b_*=\max(1/n+e_1,r_1,A_i)\)。这里 \(e_j,r_j\) 为主稿第 2 节的卷积上界。由 \(\|b\|_2^2=(D*C)(0)\)、\(\|u\|_2^2=W(0)\) 和 \(w\le W\)，有
\[
 \|b\|_2\le C_b,\quad \|b\|_\infty\le b_*,\quad
 \max_{v'\in\{u,u_1\}}\|v'\|_2\le\sqrt{V_g},\quad
 \max_{v'\in\{u,u_1\}}\|v'\|_\infty\le U_i.
\]
由 Young 不等式及 \(u(0)=u_1(0)=0\)，
\[
 \|r_0\|_2\le K_0=(1+b_E)T_m+B\sqrt{Q_a},\qquad
 \sum r_0|v'|\le R_1=(1+b_E+B)\sqrt{V_gQ_a}\quad(v'=u,u_1).
\]
对 (14) 的输入分 \(x=0\) 和 \(x\ne0\)，前者的第一、三项消失，后者用 \(\sum b r_0\le C_bK_0,\ \sum t r_0\le T_mK_0\)。故桥向量经连接分支的行范数上界为
\[
 j_g=\tfrac12\{q+z\max[(1+A_i)R_1,\ U_i(T_m+C_b)K_0+(A_i+b_*)R_1]\}.
\]

末端的三角形向量为零。保留整个 \(L\) 时，两个删除点上 \(-2L\) 分别为 \(x+k,x+k-2e\)。令 \(T_J=\sum tJ,\ C_J=\sum bJ\)。在未删项对 \(e/2\) 积分，在删项利用 \(kJ(k)b(k)\)、\(kJ(k)t(k)\) 的奇性，得到
\[
 h_1(x)=\tfrac\eta2\{d_1(t*t*J)(x)+u(x)C_J+[xb(x)-2d_1t(x)]T_J\}.     \tag{15}
\]
分出 \(J_+=J-J(0)\delta_0\)。首项及末项中 \(J(0)\) 的合并系数为
\[
 d_1(t*t)-2d_1t+xb=d_1(a*a)+xb-d_1\delta_0.
\]
中项仍保留完整 \(C_J\)。对立方对称的非负核 \(q'\)，在单位点仅轴向差分非零，其模至多 \(\|q'\|_\infty/n\)。在其余点每个坐标的差分至多 \(\sup_{x\ne0}q'(x)/n\)。用 \(\sqrt d/n=1/6,\ 3A_i\le1,\ R_b\le D_{aa}\)，得到
\[
 \|d_1t\|_\infty\le 1/n,\qquad
 \|d_1(a*a)\|_\infty\le D_2=\max(Q_a/n,D_{aa}/6),\qquad
 \|d_1(t*t)\|_\infty\le D_\psi=\max((1+Q_a)/n,(2A_i+D_{aa})/6).
\]
又有 \(\|xb-d_1\delta_0\|_\infty\le L_b=\max(e_1,2r_1,7f_1,7v/36)\)。此处 \(f_1\) 指一范数至少三处 \(D*a\) 的上界。原点的差为零，前两项分别用于一范数一、二。其余点在 \(|x|\le7\) 时用第三项，在 \(|x|>7\) 时用 \(|x|v/(|x|-1)^2\)。由 \(\sum J_+\le B,\ \sum tJ_+\le A_iB,\ C_J\le b_*A\)，
\[
 \|h_1\|_\infty\le j_h=\tfrac z2[M_0(D_2+L_b)+D_\psi B+U_i b_* A+(3/n+L_b)A_iB].
\]

### 3.2 保留后缀的两次标记

写 \(\|V'\|_{\rm row}=\sup_x\sum_s |V'(x,s)|\)，模取欧氏范数。令 \(T_1=U+I_1\)，其中 \(U\) 包括连接分支的桥位移和整个回传位移，\(I_1\) 由第二类及 \(B_{E0}\) 的内部位移得到。用同两支的完整权定义质量核 \(I_0\) 和**仅标记内部位移**的平方核 \(I_2\)。同一路径可同时给 \(U,I_1\) 贡献向量，两部分的质量有重叠。由 (5)、(10) 至 (13) 及回传的 Cauchy–Schwarz，
\[
 \begin{aligned}
 \|U\|_{\rm row}&\le u_*'=j_g+\sqrt{HK_2},\\
 I_0 1&\le q_I=z[C_oB+(C_a-C_o)m]+\alpha j_c,\\
 I_2 f_j&\le k_I\rho^j,\qquad k_I=A(o_D+o_{E0}).
 \end{aligned}                                                     \tag{16}
\]
确实 \(I_0 1=G B_D1+G(J_c/t)\)，前一项至多为 \(z\|C*a*J_c\|_\infty\)。

对向量值函数 \(v'\) 和 \(a'\ge0\) 个未标记层，点号表示收缩向量指标并求和输出状态。以 \(I_0\) 接 \(T^{a'}\) 为一条正测度，第一层内部位移为 \(Z\)，末状态为 \(r'\)。对 \(Z\cdot v'(r')\) 用 Cauchy–Schwarz，先取总质量，再以 \(|Z|^2|v'(r')|^2\) 控制被积函数的平方，得到逐点不等式
\[
 |I_1\cdot T^{a'}v'|^2\le q_I\rho^{a'}I_2 T^{a'}|v'|^2.             \tag{17}
\]
在完整末端和带权 \(f_j\) 的完整中间层上同理有
\[
 |h_1|^2\le H_2 h,\qquad |T_1 f_j|^2\le (T_2 f_j)(T f_j)\le K\rho^j f_{j+1}.
\]
又 \(|I_1 f_j|^2\le(I_0 f_j)(I_2 f_j)\)，故 \(|T_1 f_j|\le(u_*'H+\sqrt{q_I k_I H})\rho^j\)。将上述两个逐点平方界分别代入 (17)，对 \(U\) 用行范数，得
\[
 \begin{aligned}
 |T_1\cdot T^{a'} h_1|&\le X_\times\rho^{a'},&
 X_\times&=u_*' j_h+\sqrt{q_I k_I H_2},\\
 |T_1\cdot T^{a'} T_1 f_j|&\le Y_\times\rho^{a'+j},&
 Y_\times&=u_*'(u_*' H+\sqrt{q_I k_I H})+\sqrt{q_I k_I K\rho}.
 \end{aligned}                                                     \tag{18}
\]
第二行根号中多出的 \(\rho\) 来自 \(I_2 T^{a'}f_{j+1}=I_2 f_{a'+j+1}\)。这一推导既不要求 \(I_2 1\) 的一致上界，也不需要四次积分。

### 3.3 主稿的向量行范数估计

若使用主稿的 \(A_4\ge a^{*4}(0)\)，令 \(F_1(h')=\sum_l|l|\Gamma(0,h',l)\)。由 (10) 先求和 \(s\)，取 \(l=s-k,h'=j-k\)，得
\[
 \|I_1\|_{\rm row}\le \tfrac z2\|C*t*F_1\|_\infty.
\]
交换三角形端点给 \(\sum F_1=\sum |h'|J(h')\)。其中全异项受 \(\sum |h'|a(h')(a*a)(h')\le\sqrt{V_g A_4}\) 控制。对单个 \(h'\ne0\)，全异项用 \(a(h')\sqrt{(w*a)(h')(a*a)(h')}\)。当 \(h'\ne0\) 时，退化项为 \(|h'|\Delta(h')\le U_i A_i\)，其中用了 \(\Delta(h')\le t(h')^2\)。当 \(h'=0\) 时，\(F_1(0)=\sum_l|l|\Delta(l)\le\sqrt{mQ_\Delta}\)。合并得
\[
 \|F_1\|_1\le F_m=2\sqrt{mQ_\Delta}+\sqrt{V_g A_4},\qquad
 \|F_1\|_\infty\le F_*=\max(\sqrt{mQ_\Delta},U_iA_i+A_i\sqrt{Q_+D_{aa}}).
\]
用 \(C_{t0}=C_s+C_a\) 及主稿在非零点的 \(C_{t1}\le C_{t0}\) 估计 \(C*t\)，有
\[
 \|T_1\|_{\rm row}\le j_T=u_*'+\tfrac z2[C_{t1}F_m+(C_{t0}-C_{t1})F_*].
\]
于是 (18) 也可取 \(X_\times=j_Tj_h,\ Y_\times=j_T^2H\)。

[后缀估计](suffix-third-2026-12-16.md)第 2 节另给出的有限性论证同样成立。以 \(b_1(x)=|x|a(x)\)，全异项的卷积可由
\[
 \|(C*t)*[a\,(b_1*a)]\|_\infty
 \le\|\widehat D f^3\|_{10/9}\|\widehat a\|_{10/3}\|\widehat b_1\widehat a\|_{5/4}
 \le\|\widehat D f^3\|_{10/9}\|f-1\|_{10/3}^2\sqrt{V_g}
\]
控制。环面上 Young 和 Hölder 的倒指数分别满足 \(3/10+4/5=1+1/10\) 和 \(1/2+3/10=4/5\)。由 \(g(\theta)\asymp|\theta|^2\) 于原点附近以及 \(9>20/3\)，频率输入 \(gf\le 1.30\) 给出一致的 \(10/3\) 次积分界。式 (18) 的后缀证明独立于此论证，因而也可用于尚未取得频率上界的起点。

## 4. 从固定阶到普通、方向两组矩

普通源为 \(\Gamma(0,c,b')\)。固定输入差 \(x=b'-c\)，取 \(y=-c\)，平移后权为 \(\Gamma(0,x,y)\)，源中点为 \(x/2-y\)。所以源的质量、向量与平方边际依次为 \(J,0,V\)。将 \(j+1\) 阶的平方完全展开。以 \(\langle q',v'\rangle=\sum_xq'(x)v'(x)\) 记配对，则普通放宽测度的平方积分恰为
\[
 \begin{aligned}
 &\langle V,f_j\rangle+\langle J,T^j h_2\rangle
 +\sum_{a'+b'=j-1}\langle J,T^{a'}T_2 f_{b'}\rangle\\
 &\quad +2\sum_{a'+b'=j-1}\langle J,T^{a'}(T_1\cdot T^{b'}h_1)\rangle
 +2\sum_{a'+b'+c'=j-2}\langle J,T^{a'}(T_1\cdot T^{b'}T_1 f_{c'})\rangle .
 \end{aligned}                                                      \tag{19}
\]
所有指标非负，空和取零。第一项由 (6)、(8) 至多为 \((3Q_\Delta H/2+V_t\alpha A)\rho^j\)。最后两和分别有 \(j,\binom j2\) 项。由 (13)、(18)，普通正阶的质量、二阶矩上界为
\[
 \begin{aligned}
 M_j&=AH\rho^j,\\
 S_j&=(AH_2+3Q_\Delta H/2+V_t\alpha A)\rho^j
 +Aj(K+2X_\times)\rho^{j-1}+Aj(j-1)Y_\times\rho^{j-2}.
 \end{aligned}                                                      \tag{20}
\]
这也说明分离两个标记时计数为何没有额外的 \(2\)。

对方向 \(i\) 用 \(|X-e_i|\) 计矩。任意质量、相对入口中点平方矩至多为 \(c,a_2\) 的源，经 \(j\) 个中间层和一个末端后有质量上界 \(cH\rho^j\)。源、任一中间层、末端的平方积分分别至多为 \(a_2 H\rho^j,cK\rho^{j-1},cH_2\rho^j\)。在整条链的测度上用 Minkowski 得二阶矩上界
\[
 \mathcal D_j(c,a_2)=\rho^j(\sqrt{a_2 H}+\sqrt{cH_2}+j\sqrt{cK/\rho})^2.
\]
第一方向分支的后段附着给 \(\epsilon(M_j,S_j)\)。前段附着的源为 \(\Delta(c'-e_i)r_i(b')\)，其中
\[
 r_i(b')=\epsilon1_{b'=0}+1_{b'\notin\{0,e_i\}}t(b')t(b'-e_i).
\]
有 \(\sum r_i\le\epsilon+D_{aa}\)，\(\sum|b'-e_i|^2r_i(b')=\epsilon+W(e_i)-t(e_i)\)。在 \(|(c'-e_i)+(b'-e_i)|^2/4\) 中第一因子的向量积分为零，故可取
\[
 c=M_0(\epsilon+D_{aa}),\qquad a_2=[(\epsilon+D_{aa})Q_\Delta+M_0(\epsilon+Q_N)]/4.
\]
第二方向分支从 \((0,0)\) 出发。先对所有第一步方向求和，以物理原点计矩，得到 \(H\rho^j,\mathcal D_j(1,0)\)。带符号坐标置换在第一步的方向上传递，且保持原点平方标记，故各固定方向分别取得这两个上界的 \(1/n\)。再对固定方向用 \(\|X-e_i\|_{L^2}\le\|X\|_{L^2}+\sqrt{\mathrm{mass}}\)。因此方向正阶的质量、二阶矩上界为
\[
 \begin{aligned}
 M_j^{\rm dir}&=\epsilon M_j+(c+1/n)H\rho^j,\\
 S_j^{\rm dir}&=\epsilon S_j+\mathcal D_j(c,a_2)+\rho^j(\sqrt H+\sqrt{H_2}+j\sqrt{K/\rho})^2/n.
 \end{aligned}                                                      \tag{21}
\]
第二分支的固定切边已计入总阶和第一层的 \(p\)，包括 \(j=0\) 时的固定头末端。

普通及方向零阶的质量、二阶矩上界分别为 \((m,Q_\Delta)\)、\((\epsilon M_0,\epsilon Q_\Delta)\)。令 \(\mathcal J_+=\{1,3,\ldots\},\ \mathcal J_-=\{0,2,\ldots\}\)。正阶按 \(j\in\mathcal J_\pm\) 汇总 (20)、(21)，因为总阶为 \(j+1\)。零阶加到正组。各组质量、二阶矩的和记为 \(m_0,m_2\)，以 \((m_0,\sqrt{m_0m_2},m_2)\) 控制绝对矩三元组，分别得到 \(b_\pm,d_\pm\)。这些非负级数由 \(\rho<1\) 可和。若用奇偶投影，须对同一逐阶上界级数作投影。

## 5. 末次插入的配对及绝对矩收敛

### 5.1 原系数和自由逆

以下使用实际递推的非负阶项，方向指标取 \(\{\pm1,\ldots,\pm d\}\)，\(e_{-i}=-e_i\)。令 \(\mu=p(1-\epsilon_p)>0\)。普通零阶先剥离原点常数和每方向的自由出口。记第 \(r\) 阶未乘符号的普通系数为 \(\Xi_r,\Psi_{r,i}\)，方向系数为 \(\Xi^{\rm dir}_{r,h},\Pi_{r,hi}\)。它们进入各自级数的符号均为 \((-1)^r\)。特别地，方向第二分支带一个外部负号，内部阶数 \(r-1\)，两者相乘恰为 \((-1)^r\)。末层出口限制给出逐终点的不等式
\[
 \begin{aligned}
 \Psi_{r,i}&\le(p/\mu)\Xi_r,& \sum_i\Psi_{r,i}&\le(n-1)(p/\mu)\Xi_r,\\
 \Pi_{r,hi}&\le p\Xi^{\rm dir}_{r,h},& \sum_i\Pi_{r,hi}&\le(n-1)p\Xi^{\rm dir}_{r,h}.
 \end{aligned}                                                       \tag{22}
\]
这里保留了末层同一事件对所有出口的共同限制。由 (20) 至 (22) 各个固定方向的质量级数均可和。切边余项受固定 \(p\) 下的 \(p\chi\) 乘相应末次未归一化出口质量控制，方向两支分别取绝对值即可。故可先取切边阶数极限，得到两条 Fourier 方程
\[
 f=1+\widehat\Xi+\mu(\mathbf1^T+\widehat\Psi^T)v_{\rm dir},\qquad
 (D_{\rm ph}+\mu J_0+\widehat\Pi)v_{\rm dir}=f\mathbf1-\widehat\Xi^{\rm dir}.
\]
这里 \((v_{\rm dir})_i=e^{-\mathrm i\theta\cdot e_i}\widehat\tau^i(\theta)\)，\(\tau^i\) 为删去邻点 \(e_i\) 的关联边后的两点函数。采用正指数 Fourier 变换，\(D_{\rm ph}=\operatorname{diag}(e^{\mathrm i\theta\cdot e_i})\)，\(J_0\) 交换相反方向。令
\[
 G_f=\frac{D_{\rm ph}^{-1}-\mu J_0}{1-\mu^2},\quad V_f=G_fD_{\rm ph},\quad
 X_c=D_{\rm ph}^{-1}\widehat\Xi^{\rm dir},\qquad \Pi_c=D_{\rm ph}^{-1}\widehat\Pi.
\]
由 \(D_{\rm ph}J_0=J_0D_{\rm ph}^{-1}\)，\(G_f\) 是自由矩阵的逆。\(X_c,\Pi_c\) 在同一行 \(h\) 均把物理终点 \(y\) 移到 \(y-e_h\)。令 \(L_f=-V_f\)，其空间核为
\[
 (L_f)_{ih}=\frac{-1_{h=i}\delta_0+\mu 1_{h=-i}\delta_{e_h}}{1-\mu^2}. \tag{23}
\]
正项平移 \(e_h=-e_i\)，负项无平移。把每个原子按符号标记，卷积时相乘标签。对矩阵核 \(Q\) 定义
\[
 \|Q\|_{\rm lab}=\max_i\sum_{h,x}\big[Q^+(x,i,h)+Q^-(x,i,h)\big].
\]
两组相加把带标签卷积变成普通非负卷积，故此范数次乘，且支配还原符号后的绝对行和范数。由 (22)、(23)，
\[
 \|L_f\Pi_c\|_{\rm lab}\le\frac{1+\mu}{1-\mu^2}(n-1)p(d_{+,0}+d_{-,0})\le \kappa=\frac{(n-1)P}{1-P}(d_{+,0}+d_{-,0}).
\]
以下取主稿的收缩条件 \(\kappa<1\)。于是极限矩阵的逆为 \((I-L_f\Pi_c)^{-1}G_f\)。

### 5.2 同步截断与逐点配对

下式中用带标签的空间卷积，相同标签的质量相加。记号中省去 Fourier 帽子。以插入次数 \(m'\) 同步截断，定义
\[
 \begin{aligned}
 A_{[0]}&=\Psi^T,& B_{[0]}&=\Xi,\\
 A_{[m'+1]}&=\Psi^T+(\mathbf1^T+A_{[m']})L_f\Pi_c,&
 B_{[m'+1]}&=\Xi+\mu(\mathbf1^T+A_{[m']})L_fX_c.
 \end{aligned}                                                       \tag{24}
\]
这里 \(\mathbf1^T\) 的每一项均为正标签的 \(\delta_0\)。固定前缀 \(\mathbf1^T+A_{[m']}\) 的终点 \(x\)、列 \(i\) 和标签，再固定 (23) 的一项、末阶 \(r\)、行 \(h\) 和末阶物理终点 \(y\)。两条插入所到达的位置和标签完全相同，具体为

| (23) 的项 | 共同终点 | 相对于前缀的符号乘数 |
|---|---|---|
| \(h=i\) | \(x+y-e_i\) | \((-1)^{r+1}\) |
| \(h=-i\) | \(x+y\) | \((-1)^r\) |

在每行的同一前缀权和 (23) 的系数模下，出口端为 \(\Pi_{r,hi'}(y)\)，标量端为 \(\mu\Xi^{\rm dir}_{r,h}(y)\)。用 (22) 即得对任意终点、标签 \(\sigma\in\{+,-\}\) 及截断阶数
\[
 A_{[m']}^\sigma(x,i')\le(p/\mu)B_{[m']}^\sigma(x),\qquad
 \sum_{i'}A_{[m']}^\sigma(x,i')\le(n-1)(p/\mu)B_{[m']}^\sigma(x).      \tag{25}
\]
基项用 (22) 第一行。截断增加时，每个标签只增加新的非负项。含 \(m\ge1\) 次插入的行项、标量项的标签总质量分别受常数乘 \(\kappa^m,\kappa^{m-1}\) 控制，因为标量项的最后一对因子为 \(\mu L_fX_c\)，其标签总质量有限。故可取极限 \(A_*^\sigma,B_*^\sigma\)，仍满足 (25)。这就是主稿式 (2)。此处的两组均保留展开中的重叠质量。若先在同一终点对正负质量相减，标量可以相消而不同出口仍有余量，(25) 就失去了依据。

还原符号并作 Fourier 变换，有
\[
 \mathbf1^T+A_*=(\mathbf1^T+\widehat\Psi^T)(I-L_f\Pi_c)^{-1},\qquad
 B_*=\widehat\Xi+\mu(\mathbf1^T+A_*)L_fX_c.
\]
代回两条方程，注意 \(L_fX_c=-G_f\widehat\Xi^{\rm dir}\)，便得
\[
 N=1+B_*,\quad F=\mu(\mathbf1^T+A_*)G_f\mathbf1,\qquad (1-F)f=N.      \tag{26}
\]

### 5.3 从逐点配对到矩的上界系统

对非负核以 \(m_j=\sum_x|x|^j m(x)\) 表示矩，\(m_0\) 为质量。对三元组用 \((a'\odot b')_j=\sum_{r=0}^j\binom jr a'_r b'_{j-r}\)，并按标签乘法求和。由三角不等式，该乘法给出空间卷积的矩上界。令
\[
 \ell=(1-P^2)^{-1},\quad k_+=P\ell(1,1,1),\quad k_-=\ell(1,0,0),\qquad Y=k\odot d .
\]
由 (23)，\(Y\) 逐组控制 \(L_f X_c\) 的任一输入行。这里 \(b=(b_+,b_-)\) 和 \(d=(d_+,d_-)\) 专指第 4 节所得的矩三元组对。设 \(B^{[m']}\) 为 \(B_{[m']}\) 的实际两组矩。在 (24) 的标量式中，常数行贡献至多为 \(n\mu Y\le zY\)。含 \(A_{[m']}\) 的项先按前缀位置和标签对列求和，由 (25) 得到系数  \(\mu(n-1)(p/\mu)=(n-1)p\)。所以
\[
 B^{[0]}\le b,\qquad B^{[m'+1]}\le b+zY+(n-1)P B^{[m']}\odot Y.
\]
以 \(B^*\) 表示下式的非负解
\[
 B^*=b+zY+(n-1)P B^*\odot Y.                                       \tag{27}
\]
每阶未知量的系数矩阵为 \(I-(n-1)P\begin{pmatrix}Y_{+,0}&Y_{-,0}\\Y_{-,0}&Y_{+,0}\end{pmatrix}\)。被减矩阵的行和为 \(\kappa<1\)，故其对应的 Neumann 逆逐项非负。按矩阶 \(0,1,2\) 依次解出有限的 \(B^*\)，由归纳 \(B^{[m']}\le B^*\)。单调收敛给极限两组的绝对矩界。

这也说明[第二套复核](nine-review-2026-12-16.md)的特征标算法何以成立。用 \(m_0+m_1 t'+m_2(t')^2/2\) 表示三元组，模 \((t')^3\) 计算。用 \(\sigma^2=1\) 表示负标签，则 (23) 对应的上界多项式为 \(\ell[P(1+t'+(t')^2/2)+\sigma]\)。把 (27) 的等式在 \(\sigma=1,-1\) 分别求解，取半和、半差即可恢复两组。取特征标只作用于已确定的上界等式。

令 \(B^*_+=(E_*,U_+,S_+),\ B^*_-=(O_*,U_-,S_-)\)，记 \(M_2\) 为逆 Fourier 空间核的绝对二阶矩。立方群作用同时置换空间和方向，各标签分别保持协变。于是 \(N,F\) 实、偶并具有立方对称性。由 (25)、(26) 及 \((G_f\mathbf1)_i=(e^{-\mathrm i\theta\cdot e_i}-\mu)/(1-\mu^2)\)，
\[
 \begin{aligned}
 N&\ge 1-E_*-O_*,\qquad M_2(N)\le S_++S_-,\\
 M_2(F)&\le z\ell+(n-1)P\{\ell[E_*+O_*+2(U_++U_-)]+(S_++S_-)/(1-P)\}.
 \end{aligned}                                                       \tag{28}
\]
这里每个方向的末因子绝对矩至多为 \(((1-P)^{-1},\ell,\ell)\)，自由行只需取其二阶分量。

## 6. 低频配对可直接用于分数出口权重

令 \(g=1-\widehat D(\theta)\)，\(\mu_L=(1-\epsilon)/(n-1)\le\mu\le P\)。取 \(y=1.299,\delta=0.54\)，记 \(\beta=(1-\mu_L)^{-1}\)，\(a_y=yP\ell\)。使用 \(1-\delta-P>0,\ 1/\delta\ge\beta\)，以及
\[
 E_*+O_*<1,\qquad (n-1)P(E_*+O_*)<n\mu_L.
\]
由 (28) 和 \(f>0\) 有 \(N>0,1-F>0\)。零频行由对称性满足 \(A_*(0)=\psi\mathbf1^T\)。由 (25)，\(n|\psi|\le(n-1)(p/\mu)(E_*+O_*)<n\)。故
\[
 0<F(0)=\frac{n\mu(1+\psi)}{1+\mu}=1-D_0<1,\qquad D_0=N(0)/\chi.
\]
常数行在频率 \(\theta\) 给出的贡献为 \(F(0)(1-g/(1-\mu))\)。于是对 \(0<g\le\delta\)，
\[
 \frac{1-F(\theta)}g=
 \underbrace{\frac{D_0}g+\frac{1-D_0}{1-\mu}}_{\displaystyle\ge\beta}
 -\frac\mu g[A_*(\theta)-A_*(0)]G_f(\theta)\mathbf1.                 \tag{29}
\]

固定符号 \(\sigma\) 和终点 \(x\)。若 \(B_*^\sigma(x)=0\)，由 (25) 整行均为零。否则令
\[
 \lambda_i=\frac{\mu A_*^\sigma(x,i)}{p B_*^\sigma(x)},\qquad
 0\le\lambda_i\le1,\quad T'=\sum_i\lambda_i\le n-1.
\]
在完整标量 \(N-y(1-F)/g\) 上将 \(\theta\) 换成均匀带符号置换 \(\theta'\) 后平均。由立方对称性标量的值不变。式 (25) 的绝对可和性允许将平均移入终点和。固定 \(x,\sigma\) 后，保持 \(\lambda_i\) 不变，写
\[
 w'=e^{\mathrm i\theta'\cdot x},\quad X=\frac{1-\mathbb Ew'}g,\quad
 Z=\sum_i\lambda_i(e^{-\mathrm i\theta'\cdot e_i}-\mu),\quad
 H_\lambda=\frac{\operatorname{Re}\mathbb E[(w'-1)Z]}g.
\]
由独立坐标反射，\(\mathbb Ew'\) 为实数。再用 \(1-\prod c_j\le\sum(1-c_j)\) 于 \(-1\le c_j\le1\)，及 \(1-\cos(mv')\le m^2(1-\cos v')\)，对坐标置换平均，得 \(0\le X\le|x|^2,\ gX\le2\)。

**分数权重的方差引理。** 置 \(m_j=\lambda_{+j}+\lambda_{-j},\ h_j=\lambda_{+j}-\lambda_{-j}\)，以 \(c^2\) 表示 \(d\) 个余弦的总体方差。复方差取 \(\operatorname{Var}Z=\mathbb E|Z-\mathbb EZ|^2\)。不同轴的余弦协方差为 \(-c^2/(d-1)\)，因为所有轴的余弦和固定。反射使不同轴的正弦乘积均值为零，单轴正弦平方均值为 \(g(2-g)-c^2\)。所以
\[
 \begin{aligned}
 \mathbb EZ&=T'(1-g-\mu),\\
 \operatorname{Var}Z&=\frac{d\sum_j m_j^2-(T')^2}{d-1}c^2
             +\sum_j h_j^2\,[g(2-g)-c^2].
 \end{aligned}                                                       \tag{30}
\]
对指示权重，若恰选一侧的轴数为 \(r_I\)，则 \(\sum m_j^2=2T'-r_I,\ \sum h_j^2=r_I\)，正好恢复主稿公式。对一般权重，由 \(m_j^2\le2m_j\) 及 \(h_j^2\le|h_j|\le\min(m_j,2-m_j)\)，两个系数分别至多为 \(T'(n-T')/(d-1)\) 和 \(\min(T',n-T')\)。因此
\[
 \operatorname{Var}Z\le g B_{T'},\qquad B_{T'}=\frac{2n}{d-1}\min(T',n-T').
\]
由 \(\operatorname{Var}w'=gX(2-gX)\)，对两个中心化变量的乘积用 Cauchy–Schwarz 得
\[
 |H_\lambda+T'(1-g-\mu)X|\le\sqrt{B_{T'}X(2-gX)}.                    \tag{31}
\]
整个平均仅用到了标量的立方对称性。

令 \(a'=yp/(1-\mu^2)\le a_y\)。由 (26)、(29)，该终点每单位正、负组质量对标量的贡献分别为
\[
 1-gX+a'H_\lambda,\qquad -1+gX-a'H_\lambda,                         \tag{32}
\]
其中两组各用自己的 \(\lambda\)。正组由 (31) 得
\[
 H_\lambda\le -T'(1-\delta-P)X+\sqrt{2 B_{T'}X}\le e_*=
 \frac n{(d-1)(1-\delta-P)}.
\]
对 \(T'>0\) 这是关于 \(\sqrt X\) 的二次式最大值上界，对 \(T'=0\) 左侧为零。负组先以非负量 \(T'(1-g-\mu_L)X+\sqrt{B_{T'}X(2-gX)}\) 控制 \(-H_\lambda\)，再将 \(a'\) 换为 \(a_y\)。用
\[
 a_y\sqrt{B_{T'}X(2-gX)}\le (a_y^2 B_{T'}X+2-gX)/2
\]
使常数项与 (32) 的 \(-1\) 抵消。于是负组的贡献至多为
\[
 \left[g/2+a_y T'(1-g-\mu_L)+a_y^2 B_{T'}/2\right]X.
\]
括号在 \(g\) 上仿射，固定 \(g\) 时关于 \(T'\) 在 \([0,d],[d,n-1]\) 上分别仿射。故即使允许分数权重，最大值 \(u_*\) 仍只需取 \(g\in\{0,\delta\},\ T'\in\{0,d,n-1\}\)，与主稿的整数最大值相同。由 \(X\le |x|^2\) 求和得
\[
 N-y(1-F)/g\le 1-y\beta+(1+a_y e_*)E_*+u_*S_-.                     \tag{33}
\]
这一步使用了同一负组、同一终点的标量与方向系数。

对 \(\delta\le g\le2\)，自由项为 \(n\mu(1-g-\mu)/(1-\mu^2)\)。先把括号放宽至 \(1-g-\mu_L\)，再按其符号分别用系数上界 \(z\ell\) 和下界 \(n\mu_L\)。余项由 (25) 控制，得到
\[
 \begin{aligned}
 y(1-F)-gN\ge{}& y\big[1-\max\{z\ell(1-g-\mu_L),n\mu_L(1-g-\mu_L)\}\\
 &\hspace{36mm}-(n-1)P(E_*+O_*)/(1-P)\big]-g(1+E_*+O_*).
 \end{aligned}                                                       \tag{34}
\]
若 (33) 右端非正，且 (34) 右端在 \(\delta,1-\mu_L,2\) 非负，则由分段仿射性和 (26) 得 \(gf\le y\)。在 \(g=0\) 处直接用 \(\chi<\infty\)。

## 7. 结论的适用范围

主稿的四次积分取法从第 3.3 节进入 (20)。只用三次积分时从 (18) 进入同一个 (20)，再依次用 (21)、(27)、(28)、(33)、(34)。两种路线的二阶矩和低频余量各用相应一组。尤其若后续临界比较引用 \(M_2(F)\) 的具体数值，改用后缀路线时也须相应更新该数值。上述条件推论没有使用临界点处的绝对可和性，也没有单独给出事件覆盖、数值余量或临界指数的认证。
