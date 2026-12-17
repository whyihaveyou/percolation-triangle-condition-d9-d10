# 十维拼接引理：从逐终点概率核到闭约束的严格改进

2026 年 12 月 16 日。`critical_claim=false`。本稿处理 [assembly.tex](../triangle-paper/assembly.tex) 末段在十维留下的模型接口。下文引用 [共同概率稿](common-probability-review-2026-12-16.md)（共）、[无权稿](ten-unweighted-review-2026-12-16.md)（无）、[矩稿](ten-moment-review-2026-12-16.md)（矩）和[加权前缀稿](weighted-prefix-output-2026-12-16.md)（加）§§1–6 中已给出的证明。数值采用[十维主稿](short-positive-2026-12-16.md)的 16 步输入和 38 步输出。下文给出两种可分别使用的行和取值，均推出论文原表。

## 引理

在十维最近邻独立键渗流上，取 \(p_I=1/19,\ P=0.053978375397,\ z=20P\)。令 \(t=\tau_p,\ a=t-\delta_0,\ f=\widehat t\)，Fourier 变换取正指数。\(D\) 是均匀一步核，\(g=1-\widehat D\)，\(W=(|\cdot|^2t)*t\)，\(M_p=\sup gf,\ V_X=\sup_{|x|>1}W(x)\)，长度取欧氏范数。

设 \(p_I\le p\le P,\ p<p_c\)。在 \(p=p_I\) 无须附加假设。在其余点只设
\[
 M_p\le 1.30,\qquad V_X\le 0.046. \tag{1}
\]
则实际展开有绝对零至二阶矩可和的标量表示 \((1-F)f=N\)，满足 [frequencies.tex](../triangle-paper/frequencies.tex) 的 `eq:low-in`、`eq:high-in` 及十维表，且
\[
 N>0.9351,\quad M_2(N)<0.445304,\quad M_2(F)<1.836673,
 \qquad M_p\le1.29,\quad V_X<0.044971. \tag{2}
\]
这里 \(M_i\) 取逆变换后空间核的第 \(i\) 阶绝对矩。因而 (2) 在整个亚临界窗口成立。证明中无需假设正支配与标记的相容性、方向矩阵可逆性或起点的红外上界。

## 1. 起点和一般参数送入同一批局部估计

四步分块的自避路计数给 \(p_I<p_c\)，因为首步后每四步最多 \(19^4-1\) 种可行续接，收敛条件在 \(p_I\) 右侧仍成立。由[论文起点证明](../triangle-paper/seed.tex)的非回退生成函数，在空间有 \(t_{p_I}\le c_I G_{\rm rw}\)，其中 \(c_I=18/19,\ G_{\rm rw}=\sum_{j\ge0}D^{*j}\)。在起点用此式两次得到
\[
 W(x)\le \frac{c_I^2}{3}\{G_{\rm rw}^{*3}(x)+(|x|^2-1)G_{\rm rw}^{*2}(x)\}.
\]
确实，\(v_\lambda=(1-\lambda \widehat D)^{-1}\) 满足 \(-3v_\lambda\Delta_k v_\lambda=v_\lambda^3-v_\lambda^2-\Delta_k(v_\lambda^2)\)。逆变换后令 \(\lambda\uparrow1\)，左侧用非负空间和，右侧各项分别有有限极限。[起点稿 §1](seed-spatial-entry-2026-12-16.md)的坐标减二法归约到 \((2),(3),(2,1)\) 及 2 至 10 个 1 的十二类，16 步证书的 `seed` 给 \(V_X(p_I)<0.035\)。此处只用该稿 §1。

对 16 步估计，令 \(B_j\) 为非回退计数，\(H_a=\sum_{j=1}^{15}P^j B_j,\ H_r=H_a-zD,\ Q=P^{16}B_{16}\)。共 §5 和无 §1 给 \(a\le H_a+Q*t\)，绕行只计 \(H_r+Q*t\)。每个含 \(i\ge1\) 个长项的非负空间卷积，在起点先把这 \(i\) 个 \(t\) 换成 \(c_I G_{\rm rw}\)，再用 Abel 逼近。在一般参数则用 (1) 与簇指标的 Gram 正性 \(f\ge0\)。两法积分中同一个绝对多项式都可乘 \(1.30^i/g^i\)，\(i\le4<10/2\)。\(\|D*t*t\|_2^2\) 同样先写成 \((D^{*2}*t^{*4})(0)\)。这里没有对空间不等式作 Fourier 保序推断。无 §1 引用矩 §6.4 的部分只涉及多项式包络和随机游走返回尾。

记 \(\epsilon_p\) 为删去指定邻边后的绕行概率，\(\nu=t(e)\)，\(\Delta\) 为双连接核，\(\Delta(0)=1\)。置 \(d_j=D*a^{*j},\ D_j=\sup_{x\ne0}d_j(x)\)。[第一份表](../outputs/short-positive-2026-12-16.json)和[复核表](../outputs/short-positive-audit-2026-12-16.json)可共用
\[
 (d_j(0))_{j=1}^3\le(.058184,.020922,.046403),\qquad
 (D_j)_{j=1}^3\le(.007048,.016791,.030505).
\]
第二表第三个非原点数为 \(.0305040215969633\)，仅第一表单独允许 \(.030504\)。两份表共用 \(.030505\) 时仍有 \(D_1+D_2<.024,\ D_2+D_3<.048\)。绕行扣除的是同一前缀上界中的一步 \(P\)。双路的两个不同首边允许有序前缀和除以二。由无 §§1–3，取
\[
 \begin{aligned}
 &\epsilon=.00421,\quad m_\Delta=.0113,\quad Q_a=.081,\quad D_{aa}=.021,\quad A_0=.0645,\quad A_4=.422,\\
 &A_i=.0582,\qquad C_s=.138,\quad C_a=.148,\quad C_2=1.145.
 \end{aligned} \tag{3}
\]
第一行依次控制 \(\epsilon_p,\sum_{x\ne0}\Delta(x),a^{*2}(0),a^{*2}(e),a^{*3}(0),a^{*4}(0)\)，第二行控制 \(\sup_{x\ne0}t(x),\|C\|_\infty,\|C*a\|_\infty,\|C\|_2^2\)，其中 \(C=D*t*t\)。令 \(v=.046\)。由矩 §1.2 与共 §5 的首边分拆，
\[
 Q_+=\frac{19Pv}{1-20P^2},\quad W_1=A_i+Q_+,\quad V_g=zW_1,\quad Q_\Delta=190P^2v
\]
分别控制 \(\sup_{x\ne0}((|\cdot|^2t)*a)(x), W(e),\|W\|_\infty,\sum_x|x|^2\Delta(x)\)。因此起点及一般参数均已获得矩估计所用的空间输入。

## 2. 实际系数、出口和截断

用共 §§1–2 的状态和探索。写 \(P_*\) 为经通过集连接的概率，\(Z\) 为无合格枢轴的终项，\(U(c,i)\) 为尾 \(c\)、头 \(c-e_i\) 的可用出口概率，\(e_i\) 遍历二十个有向单位步。\(\mathcal T\) 为共 (R) 已含 \(p\) 的正转移。记 \(Z_r=\mathcal T^rZ,\ U_r=\mathcal T^rU,\ \mu=p(1-\epsilon_p)\)。共 (1) 的普通初态 \(o\) 在零阶取出原点质量 1 和原点每个出口 \(1-\epsilon_p\)。余下两项分别乘 \(1,p/\mu\) 得 \(\Xi^{(r)},\Psi^{(r),i}\)。普通零阶的 \(\Xi^{(0)}=1_{x\ne0}\Delta(x)\)。

固定方向 \(e\)，\(a_*\) 为关 \(0e\)、根为 0、通过集为 \(\{e\}\) 的初态。令 \(K_*\) 是关此边后的外层原点簇，\(B(0)\) 是原点的整个边星，\(t^e\) 指删点 \(e\) 的连接函数。共 (R)、(D) 给出
\[
 \begin{aligned}
 P_*&=Y-\mathcal T P_*,\qquad Y(x)=Z(x)+p\sum_{c,i}U(c,i)t^c(c-e_i,x),\\
 t(x)-t^e(0,x)&=P_{a_*}(x)+\mu t^0(e,x)-D_e P_*(x),\\
 D_e L&=p\,\mathbb E_{\{0e\}}[1_{e\notin K_*}L_{(B(0),e,\{0\},K_*)}].
 \end{aligned}
\]
这里 \(D_e\) 已付指定首切边的 \(p\)。第一支展开到 \(m\)，负号后的第二支只展开到 \(m-1\)，读出
\[
 \Xi^{(r),e}=Z_r^{a_*}+1_{r\ge1}D_eZ_{r-1},\qquad
 \Pi^{(r),e,i}=p\big[U_r^{a_*}(\cdot,i)+1_{r\ge1}D_eU_{r-1}(\cdot,i)\big]. \tag{4}
\]
两项的总阶符号同为 \((-1)^r\)。末端自由出口另付式外的 \(p\)。普通余项为 \(R_m=(-1)^{m+1}\mathcal T^{m+1}P_*\)，方向余项为 \(R_m^{a_*}-D_eR_{m-1}\)，\(R_{-1}=P_*\)。总阶零仍有 \(-D_eP_*\)。

按共 (3)，在每一阶、每个终点 \(x\)，两种出口均非负，且
\[
 \begin{array}{ll}
 \Psi^{(r),i}(x)\le (p/\mu)\Xi^{(r)}(x),&\sum_i\Psi^{(r),i}(x)\le19(p/\mu)\Xi^{(r)}(x),\\
 \Pi^{(r),e,i}(x)\le p\Xi^{(r),e}(x),&\sum_i\Pi^{(r),e,i}(x)\le19p\Xi^{(r),e}(x).
 \end{array} \tag{5}
\]
这里末层最后一条入边排除一个出口。普通单列的 \(19/20\) 因子须等到按径向权求和后使用。以下对 \(\Xi\) 构造正上界，(5) 仍保留在实际系数上，以便低频配对。

## 3. 同一正测度的位移和矩

共 §§3–4 的逐配置覆盖经逐层 BK 给共 (7)–(9)。其中三角及四边保留整个边不交事件，允许空路，重复的非空路仍需不同证据。令 \(\mathcal K,\mathcal L\) 为共 (7) 对头求和的末端核和中间核。若状态为 \((a',w')\)，单点回传到 \((c,b)\) 的权为
\[
 1_{c\ne a'}1_{b=a'}\mathcal K((a',w'),c).
\]
前层只传回删点。下一层按共 §3.2 以 \(t\) 放宽该点指标。普通源为 \(S(c,b)=\Gamma(0,c,b)\)。两种方向首源为
\[
 S_1^e=\epsilon_p\Gamma(e,c,b),\qquad
 S_2^e=\Delta(c-e)\big[\epsilon_p1_{b=0}+1_{b\notin\{0,e\}}t(b)t(b-e)\big].
\]
对实际阶 \(r=j+1\ge1\)，共 (8)–(9) 给出
\[
 \begin{aligned}
 \Xi^{(j+1)}(x)&\le [S\mathcal L^j\mathcal K](x),\\
 \Xi^{(j+1),e}(x)&\le [(S_1^e+S_2^e)\mathcal L^j\mathcal K](x)+F_{j+1}^e(x),\\
 F_{j+1}^e&=\begin{cases}\delta_{00}\mathcal K_e&j=0,\\
 \delta_{00}\mathcal L_e\mathcal L^{j-1}\mathcal K&j\ge1.
 \end{cases}
 \end{aligned} \tag{6}
\]
\(\delta_{00}\) 只给状态 \((0,0)\) 质量 1。下标 \(e\) 仅固定第一头，\(\mathcal L_e=M_e+C_e\) 从第一内层就含回传。方向零阶另用 \(\Xi^{(0),e}(x)\le\epsilon_p\Delta(x-e)\)。

**带位移的推前。** 定义状态差 \(u=w'-a'\)，中点 \(m(a',w')=(a'+w')/2\)。将输入平移到 \((0,u)\)，在半格 \(\tfrac12\mathbb Z^{10}\) 上定义正核
\[
 \mathsf L(u,r';d)=\sum_{c,b}\mathcal L((0,u),(c,b))
 1_{b-c=r'}1_{d=(c+b-u)/2},\qquad
 \mathsf K(u;d)=\sum_x \mathcal K((0,u),x)1_{d=x-u/2}. \tag{7}
\]
固定头同法。对任一源 \(S'\) 和入口 \(o'\) 取 \(\mathsf S_{o'}(u;d)=\sum_{c,b}S'(c,b)1_{b-c=u}1_{d=(c+b)/2-o'}\)。普通取 \(o'=0\)，方向取 \(o'=e\)。在状态差上作矩阵乘法，在 \(d\) 上作卷积。给定输入位置、输出差和增量，可由输出中点加减半个差唯一还原输出点对。每一条链满足
\[
 (m_{\rm first}-o')+\sum_i(m_{i+1}-m_i)+(x-m_{\rm last})=x-o'. \tag{8}
\]
由共同平移协变性，推前乘积在 \(d=x-o'\) 的值逐点等于 (6) 相应上界在 \(x\) 的值。点源也可先取 \(o'=0\) 再整体平移。于是任意非负权 \(b_*(x-o')\) 都可先乘到 (6)，再对同一链测度积分 \(b_*(\sum d)\)。这包括 \(1,|\cdot|,|\cdot|^2\)。

**逐项识别。** 输入切尾移至 0，头为 \(e'\)，接触为 \(l+k\)。把共 (7) 代入本稿 (7)，每一条连接或末端都有共同权
\[
 p\,1_{l+k\notin\{0,e'\}}t(u-l-k)t(l-e'),\qquad d_b=l+(k-u)/2.
\]
以下 \(s=c-b\)，\(u_*\) 表示共 (7) 内求和的三角或四边起点。表中位移为整步增量。

| 通道 | 换元 | 余因子 | 增量 |
|---|---|---|---|
| I | \(l=b\) | \(1_{s=k}t(k)\) | \(d_b\) |
| D | \(l=b,\ i=u_*-b\) | \(1_{s\ne k}a(i)\Gamma(i,k,s)\) | \(d_b+(s-k)/2\) |
| E | \(l=u_*,\ q'=b-l\) | \(1_{k\ne q'+s}\Box(0,k,q',q'+s)\) | \(d_b+q'+(s-k)/2\) |
| 末端 | \(l=u_*\) | \(\Gamma(0,k,x-l)\) | \(x-u/2\) |
| 回传 | \(l=u_*,\ b=0\) | \(1_{c\ne0}\Gamma(0,k,c-l)\) | \((c-u)/2\) |

前三行输出差为 \(-s\)，回传为 \(-c\)。故乘 \(t(k)\) 的公共桥求和得到共 (10) 的 \(G_b\)，三种连接和末端分别以余因子除 \(t(k)>0\) 抵消该因子。写 \(J_\triangle(k)=\sum_x\Gamma(0,k,x)\)，\(\phi=J_\triangle/t\)，\(R_0\) 为反射。按共 (11) 的记号，
\[
 \sum_d\mathsf K(u;d)=h(u)=(G_b\phi)(u),\quad
 \sum_d\mathsf L(u,r';d)=T(u,r'),\quad
 T=G_b(I+B_D+B_E)R_0+C_r,\quad
 C_r(u,r')=1_{r'\ne0}\mathcal K((0,u),-r'). \tag{9}
\]
而在同一求和式中先乘 \(|d|^2\) 则得到矩 §§1–2 的 \(h_{[2]},T_{[2]}\)。例如回传若直接沿用末端位移会多出 \(c/2\)。在 \(l=0,k=e_2,e'=e_1\) 的桥上，删除 \(c=0\) 后中心一阶和为 \(k\Delta(k)/2\ne0\)。矩 §2.3 先付后缀，再对非负平方恢复删点，计入 \(K_2H\)。这里没有把有符号内积的上界从实际事件转移到放宽后的事件。

## 4. 从一次标记到全阶及行和的取值精度

先用主稿的局部常数。令 \(M_\Delta=1+m_\Delta,\ B_*=2m_\Delta+A_0,\ A=M_\Delta+B_*,\ g_0=.024z,\ g_+=.072z,\ \alpha=g_0+g_+\)。无 §§2–3 的桥零列、非零列及 \(B_D,B_E\) 行界给
\[
 \begin{aligned}
 b_E&=\max\{B_*,\sqrt{m_\Delta/20}+2Q_a+A_0\},\qquad q=\alpha(1+b_E)+zC_aB_*,\\
 H_0&=g_0 M_\Delta+g_+\max(2\epsilon+D_{aa},2v),\qquad \rho_0=q+H_0,\\
 &\sum J_\triangle\le A,\quad (T-C_r)1\le q,\qquad C_r1\le h\le H_0,\qquad T1\le\rho_0<.177.
 \end{aligned} \tag{10}
\]
例如 \(B_E\) 的非零行在零列用 \(\Delta(k)/t(k)\le\sqrt{\Delta(k)}\le\sqrt{m_\Delta/20}\) 加 \(Q_a\)，非零列和用 \(Q_a+A_0\)。这里采用主稿的宽行界即可。

令 \(f_j=T^jh\)，区别于 \(f=\widehat t\)。对 \(M=T-C_r\)，矩 §1.1 给 \(M G_b=G_b M^*\)，其中星号是权 \(t\) 下的转置。令 \(\eta_0=\phi,\ \eta_{j+1}=M^*\eta_j+H_0\rho_0^j\phi\)。因 \(C_rf_j\le H_0\rho_0^j h\)，归纳得 \(f_j\le G_b\eta_j\)，且 \(\sum t\eta_{j+1}\le q\sum t\eta_j+H_0\rho_0^j A\le A\rho_0^{j+1}\)。由此有 \(\sum t f_j\le\alpha A\rho_0^j\) 和 \(\sup_b\sum_k t(k-b)f_j(k)\le z(C_s+C_a)A\rho_0^j\)。用 §3 表中的位移和余因子，矩 (12)–(15) 给出末端平方常数 \(H_2\) 和一步平方常数 \(K\) 的估计
\[
 \|h_{[2]}\|_\infty\le H_2,\qquad \|T_{[2]}f_j\|_\infty\le K\rho^j. \tag{11}
\]
下表各行均给 \(h\le H,\ T1\le\rho,\ \rho\ge\rho_0\) 及 (11)。第一行向上包住主稿 `local_upper` 的数，根号允许向上取整。第二行保留原先 (11) 的证明，仅在以下全阶求和时更换常数。

| 取值 | \(H\) | \(\rho\) | \(H_2\) | \(K\) |
|---|---:|---:|---:|---:|
| 归档值的有理上界 | .0333534541 | .1768459982 | .0731174714 | .0422059297 |
| 直接使用 .177 | .030 | .177 | .073118 | .042207 |

**第二行的依据。** 无 (2) 给 \(t(k)\le zD_1\) 于 \(|k|>1\)，\(a^{*2}(k)\le z(D_1+D_2)\) 于 \(k\ne0\)。故
\[
 \sup_{k\ne0}\phi(k)\le\max\{2\epsilon+D_{aa},z(3D_1+D_2)\}<.041,
 \qquad h\le g_0M_\Delta+.041g_+<.029390<.030. \tag{12}
\]
后缀 \(f_j\) 没有变。原来的一步平方界仍以较大的 \(H_0\) 计费，\(\rho_0^j\le .177^j\)。因而可以同时用 \(\|f_j\|_\infty\le .030\cdot .177^j\) 和第二行的 (11)。

**一次插入足够。** 在 (8) 的链测度上，若源质量、源中点关于入口的平方积分分别至多为 \(c,a_2\)，则第 \(j+1\) 阶质量至多为 \(cH\rho^j\)。各段平方积分依次至多为
\[
 a_2H\rho^j,\qquad c\rho^i K\rho^{j-1-i}\quad(0\le i<j),\qquad cH_2\rho^j .
\]
中间一项正是 (11) 作用于右方的 \(f_{j-1-i}\)，已经包含末端质量。由同一 \(L^2\) 空间内的 Minkowski 不等式，总平方至多为
\[
 \mathcal D_j(c,a_2)=\rho^j\left(\sqrt{a_2 H}+\sqrt{cH_2}+j\sqrt{cK/\rho}\right)^2. \tag{13}
\]
此式由选定的一整行常数重新推得。无需对 \(T_{[2]}\) 假设任意有界输入上的范数界，也无需两次插入一阶算子。

普通源固定差 \(u=b-c'\)，取 \(y'=-c'\)。源权为 \(\Gamma(0,u,y')\)，位移为 \(u/2-y'\)。先对全部终点求和后，给定后缀相对变量，其权与剩余位移都与 \(y'\) 无关。反射 \(y'\leftrightarrow u-y'\) 消去源与后缀的交叉项。由矩 (10)–(11) 的中心平方界，普通正阶质量与平方上界为
\[
 M_j^+=AH\rho^j,\qquad S_j=(3Q_\Delta H/2+Q_+\alpha A)\rho^j+\mathcal D_j(A,0). \tag{14}
\]
其中源平方的零点和双连接项用 \(H\rho^j\)，其余用 \(\sum t f_j\)。反射只用于完整的放宽测度。固定终点或固定出口后没有这项对消。

方向入口为 \(e\)，取 \(c=M_\Delta(\epsilon+D_{aa})\)，\(4a_2=(\epsilon+D_{aa})Q_\Delta+M_\Delta(\epsilon+W_1-p_I)\)。由 (6) 得方向矩的四行上界。

| 来源 | 质量 | 对 \(x-e\) 的二阶矩 |
|---|---:|---:|
| 零阶 | \(\epsilon M_\Delta\) | \(\epsilon Q_\Delta\) |
| \(S_1^e\) | \(\epsilon M_j^+\) | \(\epsilon S_j\) |
| \(S_2^e\) | \(cH\rho^j\) | \(\mathcal D_j(c,a_2)\) |
| \(F_{j+1}^e\) | \(H\rho^j/20\) | \(\rho^j(\sqrt H+\sqrt{H_2}+j\sqrt{K/\rho})^2/20\) |

第三行中括号因子对 \(b\) 求和及乘 \(|b-e|^2\) 求和分别为 \(\epsilon_p+a^{*2}(e),\epsilon_p+W(e)-\nu\)。\(c'-e\) 在 \(\Delta(c'-e)\) 下对称，给出上述中点平方界。第四行先合计全部首头，得 \(\delta_{00}\mathcal L^j\mathcal K\)。同时旋转头和终点，故每个固定头的质量和关于**原点**的平方积分各占 \(1/20\)。再用 \(\|x-e\|_{L^2}\le\|x\|_{L^2}+\|1\|_{L^2}\)。这也适用于 \(j=0\)，没有逐点均分。

各行分别合计所含的阶，记结果为 \(u_{0,l},u_{2,l}\)。在各行各阶的测度不交并上用 Cauchy–Schwarz，取 \(r_i=\sum_l u_{i,l}\ (i=0,2),\ r_1=\sum_l\sqrt{u_{0,l}u_{2,l}}\)。特别地
\[
 r_0=\epsilon\left(M_\Delta+\frac{AH}{1-\rho}\right)+(c+1/20)\frac H{1-\rho}.
\]
普通偶、奇阶的质量和平方上界为
\[
 E=m_\Delta+\frac{AH\rho}{1-\rho^2},\quad O=\frac{AH}{1-\rho^2},\qquad
 S_E=Q_\Delta+\sum_{j\ {\rm odd}}S_j,\qquad S_O=\sum_{j\ {\rm even}}S_j. \tag{15}
\]
奇阶对应偶数 \(j\)。所有级数至多是二次多项式乘几何项。这里有一处舍入陷阱。单把 \(\rho_0\) 改成 \(.177\) 而保留 \(H_0\)，则 (15) 给 \(E>.017994194220>.017988\)。这说明仅从显示的收缩率无法照抄频率表。用上表第一行或连同 (12) 用第二行即可修复。

## 5. 取极限、方向平移和逆矩阵

由 (5)、(13)–(15) 全部系数按阶绝对可和，带权 \(1+|x|^2\) 也成立，因为入口距原点为 1。在固定的亚临界 \(p\)，共 (4) 给 \(m\ge1\) 时
\[
 \|R_m^o\|_1\le\chi(p)\mu\sum_i\|\Psi^{(m),i}\|_1,\qquad
 \|R_m^e\|_1\le\chi(p)\sum_i\|\Pi^{(m),e,i}\|_1.
\]
两边对应的末阶质量趋零，故可先取无限阶极限。既不需要 \(\chi\) 在窗口上一致有界，也不对余项求导。

令 \(\tau^i(x)=t^{e_i}(0,x)\)，上标指删点。出口头为 \(c-e_i\)，从头看删点为 \(e_i\)，故
\[
 t^c(c-e_i,x)=\tau^i(x-c+e_i),\qquad t^0(e_i,x)=\tau^{-i}(x-e_i).
\]
前者变换后有相位 \(e^{ik\cdot c}e^{-ik\cdot e_i}\)，后者变换后为 \(e^{ik\cdot e_i}\widehat\tau^{-i}\)。因此置 \(u_i=e^{-ik\cdot e_i}\widehat\tau^i\)，\(D_k=\operatorname{diag}(e^{ik\cdot e_i})\)，\(J\) 交换相反方向。去掉阶号表示按 \((-1)^r\) 求和。由 §2 的两个有限等式及本稿 (4) 得
\[
 f=1+\widehat\Xi+\mu(\mathbf1+\widehat\Psi)^Tu,\qquad
 (D_k+\mu J+\widehat\Pi)u=f\mathbf1-\widehat\Xi^{\rm dir}. \tag{16}
\]

对空间矩阵核以 \(m_j(B)=\max_i\sum_{l,x}|x|^j|B_{il}(x)|\) 记行矩，\(j=0,1,2\)，\(0^0=1\)。行向量求和，列向量取最大分量。对变换记号仍取其空间矩。设 \((b\odot d)_j=\sum_{i=0}^j\binom ji b_i d_{j-i}\)。逐空间卷积、逐指标收缩给 \(m(BC)\le m(B)\odot m(C)\)。令 \(R_*=(1-\epsilon)^{-1}\)。共 §4.1 的联合协变性使各普通出口的径向矩相等。对 (5) 先求和再均分，逐列得
\[
 \psi=\frac{19 R_*}{20}\big(E+O,\sqrt{(E+O)(S_E+S_O)},S_E+S_O\big).
\]
方向行已固定入口，直接取出口总和。乘相位的次序由 (16) 决定，
\[
 \Pi_c=D_k^{-1}\widehat\Pi,\qquad m(\Pi_c)\le\pi=19P(r_0,r_1,r_2),\qquad
 m(\widehat\Xi^{\rm dir})\le X_*=(r_0,r_0+r_1,r_0+2r_1+r_2). \tag{17}
\]
左乘使第 \(i\) 行每项位置都变为 \(x-e_i\)。右端方向列仍在绝对坐标，故用 \(|x|\le|x-e_i|+1\)。例如 \(\widehat\Pi=D_kJ\) 的入口二阶矩为零，右乘 \(D_k^{-1}\) 却给 4。

由 \(D_k J=J D_k^{-1}\) 得
\[
 G_f=\frac{D_k^{-1}-\mu J}{1-\mu^2},\qquad V_f=G_fD_k,\qquad
 G=(I+V_f\Pi_c)^{-1}G_f.
\]
写 \(l_0=(1-P)^{-1},l_1=(1-P^2)^{-1}\)，则自由逆矩界为 \(b=(l_0,l_1,l_1)\)，\(V_f\) 的矩界为 \((l_0,Pl_1,Pl_1)\)。后者恒等项的位移为零。取 \(\kappa=(l_0,Pl_1,Pl_1)\odot\pi\)。由 §4 分别求和，\(r_0<.007505\)，\(\kappa_0=19Pr_0/(1-P)<.00814\)。绝对行范数收敛给出双侧逆。矩 §4.2 对正 Neumann 上界级数逐阶递推得到
\[
 G_i^*=\frac{b_i+\sum_{j=1}^i\binom ij\kappa_j G_{i-j}^*}{1-\kappa_0},\qquad
 m(G-G_f)\le c^*=\kappa\odot G^*=G^*-b . \tag{18}
\]
最后一个等号是在同一上界级数里移去零次项。

令 \(L_G=\mu(\mathbf1+\widehat\Psi)^TG\)。由 (16) 消元，
\[
 (1-F)f=N,\quad F=L_G\mathbf1,\quad N=1+\widehat\Xi-L_G\widehat\Xi^{\rm dir},\qquad
 m(L_G)\le Z=z(1+\psi_0,\psi_1,\psi_2)\odot G^* .
\]
先保留 \(L_G\) 的整行指标再收缩，得到
\[
 \begin{aligned}
 M_2(F)&\le Z_2,\qquad M_2(N)\le S_E+S_O+(Z\odot X_*)_2,\\
 N_b&=1+E+Z_0r_0,\qquad N_+=N_b+O,\\
 2-N_+&\le N(k)\le N_b-\sum_{r\ {\rm odd}}\widehat\Xi^{(r)}(k)\le N_+ .
 \end{aligned} \tag{19}
\]
带符号坐标置换同时置换方向指标，\(J\) 与这些置换交换，故上式各完整标量收缩均群不变。实空间为实，再用中心反演得实偶性。下表的 \(N_+\) 界给 \(N>.9351\)，由 Gram 正性 \(f\ge0\) 和等式得 \(f>0,\ 1-F>0\)。至此才使用分母正性。

## 6. 构造论文两条频率不等式

令 \(y=1.29,\ h_{\rm ph}=.5,\ m_{\rm ph}=(1-\epsilon)/19=.05241\)。于是 \(m_{\rm ph}\le\mu\le P\)。取
\[
 \begin{aligned}
 F_c&=\mu(\mathbf1+\widehat\Psi)^T(G-G_f)\mathbf1,\qquad
 Q_c=(1+\psi_0)c^*_2+2\psi_1c^*_1+\psi_2c^*_0,\\
 \beta&=\frac{1+m_{\rm ph}-\pi_0}{1-m_{\rm ph}^2},\quad B=\beta-zQ_c,\qquad
 R=z[\psi_0l_0+(1+\psi_0)c^*_0].
 \end{aligned} \tag{20}
\]
因 \(F_c\) 为完整的群不变标量，矩 (21) 和 (18) 给 \(|F_c(0)-F_c(k)|\le gzQ_c\)。

**低频。** 写 \(\widehat\Psi(0)=\bar\psi\mathbf1,\ \widehat\Pi(0)\mathbf1=\theta\mathbf1\)，由协变性可如此取值。\(|\bar\psi|\le\psi_0<1,\ |\theta|\le\pi_0<1+m_{\rm ph}\)。置 \(d_0=N(0)/\chi(p)\)。由 (16) 在常向量上的作用，
\[
 0<F(0)=\frac{20\mu(1+\bar\psi)}{1+\mu+\theta}=1-d_0<1.
\]
将自由逆中 \(\widehat\Psi(0)\) 的贡献单列，令 \(L_\Psi=\mu(\widehat\Psi(k)-\widehat\Psi(0))^TG_f(k)\mathbf1\)，得到
\[
 \frac{1-F(k)}g=\frac{d_0}g+(1-d_0)\frac{1+\mu+\theta}{1-\mu^2}
 +\frac{F_c(0)-F_c(k)}g-\frac{L_\Psi}g\ \ge B-\frac{L_\Psi}g. \tag{21}
\]
此处 \(0<g\le .5\)，前两项之和至少为 \(\beta\)，因 \(1/g\ge2>\beta\)。

对每个实际阶 \(r\)、终点 \(x\)，置 \(b_{r,x}=\Xi^{(r)}(x)\)。若其为零，(5) 使全部对应出口为零。否则由 (5)，向量 \(\Psi^{(r),i}(x)/(R_* b_{r,x})\) 在 \([0,1]^{20}\) 中且坐标和至多 19。按 [frequencies.tex](../triangle-paper/frequencies.tex) 的凸分解取子集指标的凸组合，记权为 \(\lambda_{r,x,I}\)，\(|I|\le19\)。令
\[
 b_{r,x,I}=b_{r,x}\lambda_{r,x,I},\qquad a_{\rm ph}=y\mu R_* /(1-\mu^2)\le .07013084 .
\]
保留空集，故各子集质量之和仍是同阶同终点的分子质量。取 \(k'\) 为 \(k\) 的均匀带符号坐标置换，令
\[
 w_x=e^{ik'\cdot x},\qquad X_x=(1-\mathbb E w_x)/g,\qquad
 H_{x,I}=\Re\mathbb E\left[(w_x-1)\sum_{i\in I}(e^{-ik'\cdot e_i}-\mu)\right]/g .
\]
对整个 \(L_\Psi\) 施行轨道平均，因 \((G_f\mathbf1)_i=(e^{-ik\cdot e_i}-\mu)/(1-\mu^2)\)，得 \(yL_\Psi/g=\sum_{r,x,I}(-1)^r b_{r,x,I}a_{\rm ph}H_{x,I}\)。对 (19) 中奇阶作同一平均，\(-\mathbb E w_x=-1+gX_x\)。置 \(J_+,J_-\) 分别为偶阶、奇阶的三元指标集，由 (19)、(21) 得
\[
 N-y(1-F)/g\le N_b-yB+\sum_{J_+} b_{r,x,I}a_{\rm ph}H_{x,I}
 +\sum_{J_-} b_{r,x,I}(-1+gX_x-a_{\rm ph}H_{x,I}). \tag{22}
\]
每个固定 \(g>0\) 的求和绝对收敛。由 \(0\le X_x\le |x|^2\)，\(\sum_{J_+}b_{r,x,I}\le E\)，\(\sum_{J_-}b_{r,x,I}X_x\le S_O\)。这就是 `eq:low-in`。这里使用实际系数的 (5)，正测度仅负责总量和矩预算。分解不要求各子集权自身协变。

**高频。** 自由逆常数出口项为 \(20\mu(1-g-\mu)/(1-\mu^2)\)，其余项绝对值至多为 (20) 的 \(R\)。将括号增至 \(1-g-m_{\rm ph}\)，依其正负分别用系数的上、下界，得到 `eq:high-in`
\[
 1-F\ge1-\max_{t'\in\{20P/(1-P^2),20m_{\rm ph}\}} t'(1-g-m_{\rm ph})-R,
 \qquad N\le N_+ . \tag{23}
\]

**数值衔接。** [同名程序](ten-gluing-2026-12-16.py)从 §4 的两行分别计算 (13)–(20)。对 \(P_2(j)=a_0+a_1j+a_2'j^2\) 用
\[
 \sum_{j\ge0}P_2(j)t'^j=\frac{a_0}{1-t'}+\frac{a_1 t'}{(1-t')^2}+\frac{a_2't'(1+t')}{(1-t')^3},
\]
在 \(\rho,-\rho\) 处取同一多项式的半和、半差。根号向上取至 \(10^{-16}\)。下列中间两列按不等号方向保留十二位，见[输出](../outputs/ten-gluing-2026-12-16.json)。末列为论文使用的界。

| 项目 | 归档值的有理上界方案 | 直接使用 .177 | 论文界 |
|---|---:|---:|---:|
| \(r_0\le\) | .007503927817 | .007178076172 | .007505 |
| \(19Pr_0/(1-P)\le\) | .008135064379 | .007781806169 | .00814 |
| \(B\ge\) | .952955443088 | .957738027317 | .95295544 |
| \(N_b\le\) | 1.027081098422 | 1.025981103650 | 1.02708110 |
| \(E\le\) | .017987993596 | .017321140305 | .017988 |
| \(S_O\le\) | .146651047808 | .146593835924 | .14665105 |
| \(R\le\) | .070613574249 | .065280504057 | .07061358 |
| \(N_+\le\) | 1.064899277309 | 1.059998845484 | 1.06489928 |
| \(N\ge\) | .935100722691 | .940001154516 | .91 |
| \(M_2(N)\le\) | .445303755167 | .438183061647 | .65 |
| \(M_2(F)\le\) | 1.836672021489 | 1.816592863160 | 2.10 |

表中的 \(S=S_O\)。主程序 `local_upper.cost` 为 \(Q_c\)，须扣 \(zQ_c\)。[论文核对程序](../triangle-paper/verify_interfaces.py)取[复核程序](audit-short-positive-2026-12-16.py)运行时的 `cost`，该量已为 \(zQ_c\)，二阶多项式系数按 \(1/2!\) 存放，取矩时已乘回 2。上表直接采用未除阶乘的矩，第一列数值允许比原程序略宽。

[论文接口记录](../triangle-paper/interfaces.json)的 `contraction.10` 以 \(10^{-10}\) 为单位，依次给 \(.1768459982,.0075039279,.0081350644\)。上表第一套的 \(r_0\) 和归一化行界仍分别小于后两数。第二套直接使用 \(.177\)，无须把它解释为第一套证书的未舍入值。

取论文 \(A_{\rm ph}=.07013084,\ c_{\rm ph}=20/9\)。有 \(A_{\rm ph}c_{\rm ph}\le1-h_{\rm ph}-P\)，\(19A_{\rm ph}\ge1/2\)。每个 \((x,I)\) 的变量由同一随机 \(k'\) 构造，满足论文轨道方差不等式。用 `lem:exit` 于 (22)，对 (23) 的两条仿射函数各验 \(.5,2\) 两端，按论文末列得到
\[
 L_*>.009174,\qquad H_*>.041304.
\]
故 \(g>0\) 时 \(gN\le y(1-F)\)，由正性得 \(gf\le y\)。零频用 \(f(0)=\chi(p)<\infty\)。这在起点第一次给出 \(M_{p_I}\le1.29\)。

## 7. 空间输出与窗口延拓

对 (16) 得到的同一 \(t,f,N,F\)，现在有 \(0\le gf\le1.30,\ N\ge.91,\ M_2(N)\le.65,\ M_2(F)\le2.10\)。第 5 节还给出实偶性、全部坐标反射与置换不变性、绝对可和性。因此可直接用加 §§1–6。具体地，二阶矩允许逐项两次求导，\(1/(1-F)=f/N\)。在长项中对 \((1-F)f=N\) 求导得到加 (2)，短项和长项则来自空间中的
\[
 t\le\sum_{j=0}^{37}P^jB_j+P^{38}B_{38}*t .
\]
加 §§4–6 的 28 个近区轨道和 39 个远区代表覆盖 \(|x|>1\)。[38 步主证书](../outputs/weighted-prefix-output-2026-12-16.json)的 `standalone_sufficient_conditions` 与以上输入逐项一致，给
\[
 V_X\le\frac{4497050201376442383}{10^{20}}<.044971<.046 . \tag{24}
\]
[第二份加权复核](../outputs/weighted-prefix-audit-2026-12-16.json)的近区上界为 \(.04529271576\)，足供严格改进 \(.046\)，单用它推不出 (24)。主证书读取 `expanded-vx` 的记录另作系数对照，前六节的积分只用所列标量输入。本证明不用加 §7 或旧系数结论，也不用矩 §6.5 的加强值。

综上，起点先有空间比较与 \(V_X<.035\)，继而有 16 步表、(10)–(19)、频率估计，最后才有 38 步输出。一般参数在 (1) 下依同一次序严格改进两项。取任意 \(p_I\le b\le P,\ b<p_c\)。在 \([p_I,b]\) 上用 \((1+|x|^2)t_b(x)\) 的可和性支配，连接事件可用有限盒一致逼近，故 \(t_p\) 在带二次权的 \(\ell^1\) 中连续。由卷积和 Fourier 变换的连续性，\(\max(M_p-1.30,V_X-.046)\) 连续。它在起点严格为负，在任何非正处又严格为负，故没有首个零点。任取 \(b\) 即证引理。\(\square\)

**与论文结论的衔接。** 这给出 [application.tex](../triangle-paper/application.tex) 中 `prop:boot` 的十维前提。也可直接展开 \(D*t^{*3}\)，由 §1 得
\[
 U_p=3d_1(0)+3d_2(0)+d_3(0)\le3(.0582)+3(.021)+.046403=.284003<.285.
\]
故可直接应用[论文窗口推论](../triangle-paper/overview.tex)十维行及其[证明](../triangle-paper/criterion.tex)。其中起点易感性采用论文 `prop:seed` 的 \(95.63\)，给 \(p_c\le Q<.053325\) 和 \(\triangle_{p_c}\le5.415\)。该应用先排除 \(p_c>P\)，临界三角和再由单调收敛得到。起点易感性下界未进入本引理的延拓。

**核对范围。** 在所引局部引理和已存有理数界下，十维从实际系数到两条严格改进没有剩余的接口假设。同名程序只核对版本、组合界、矩的求和、相位表和空间输入输出。它不重跑随机游走或积分审计，也不验证无限图事件证明。窗口定理和临界指数的外部定理沿用论文，本文没有对整篇临界证明作独立形式认证。
