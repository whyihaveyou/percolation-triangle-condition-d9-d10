# 九维连接引理：从首枢轴系数到联合自举

2026 年 12 月 16 日。对应 [assembly.tex](../triangle-paper/assembly.tex) 的九维部分。`critical_claim=false`。

**审查结论。** 采用[共同概率稿](common-probability-review-2026-12-16.md)（下称 P）的修正展开，可以消去“各估计使用同一核、同一入口平移”的附加前提。下面的 (5) 是逐终点支配，(6)–(9) 在其右边的同一正测度上计算，(11) 则回到左边的真实系数逐点配对。回传允许连续发生。起点的第一次矩估计只需空间游走界。没有发现还需要独立假设的九维接口估计。

本文用 [无权稿](nine-unweighted-review-2026-12-16.md)（U）§§1–5 的解析不等式、[矩稿](nine-moment-review-2026-12-16.md)（M）§§2–3 的局部估计和[空间稿](nine-space-review-2026-12-16.md)（W）§§1–6 的条件空间估计。数值沿用正文 `original` 所用的整组输入。文末区分解析证明、有限复算及引用范围。

## 连接引理

在最近邻独立键渗流中，取 \(d=9,n=18,p_I=1/17,P=3/50,z=nP\)，\(p\in[p_I,P]\cap[0,p_c)\)。令 \(D\) 为均匀一步核，\(t(x)=\mathbb P_p(0\leftrightarrow x)\)，\(f=\widehat t\)，\(g=1-\widehat D\)，正指数变换。置 \(W_p=(|\cdot|^2t)*t\)。按 \(0,e_1,2e_1,e_1+e_2,\{|x|_1\ge3\}\) 五类取 \(W_p\) 的上确界，记向量为 \(w_p\)，前三个非零代表取其带符号置换轨道。设
\[
 w_p\le (.139,.138,.06251,.0732,.071),\qquad
 p=p_I\quad\text{或}\quad \sup gf\le 1.30.                                      \tag{1}
\]
则存在实、偶、立方对称且绝对二阶矩有限的空间核，其变换 \(N,F\) 满足
\[
 (1-F)f=N,\qquad N\ge .918610843,\qquad M_2(N)\le .468302880,\qquad M_2(F)<2.069196,
\]
其中 \(M_2\) 取逆变换的 \(\sum_x |x|^2|\cdot|\)。它们满足[频率节](../triangle-paper/frequencies.tex)九维行的 `low-in` 与 `high-in`。因此
\[
 \sup gf\le1.299,\qquad w_p<(.138591,.137910,.062506,.073102,.070605).           \tag{2}
\]
在 \(p_I\) 空间前提自动满足。由连续性，(2) 在整个上述亚临界窗口成立，且 \((D*t^{*3})(0)<.365189\)。

### 1. 两个删边操作与真实出口

**证明。** 方向指标 \(i\in\{\pm1,\ldots,\pm9\}\)，\(e_{-i}=-e_i\)。记 \(B(a)\) 为点 \(a\) 的关联边全体，\(t^a(j,X)\) 为关掉 \(B(a)\) 后的连接概率。在状态 \(s=(B,h,L,A)\) 中关掉 \(B\)，入口为 \(h\)，\(L\) 是空集或上次切尾的单点集。\(H(h,X;A)\) 要求相连且每条简单开路都碰到 \(A\)，计两端及空路。枢轴 \((c,j)\) 按删去该边后 \(c\) 在入口侧、\(j\) 在目标侧定向，以 \(H(h,c;A)\) 为合格条件。\(E'\) 是 \(H\) 成立且无合格枢轴。记其两种概率为 \(P_s(X),Z_s(X)\)，分别对应 \(H,E'\)。

实际使用的初态满足 \(B\subseteq B(h),L=\varnothing\)，转移后的状态满足 \(B=B(a),L=\{a\},h\ne a\)。对未禁边 \(b=(c,j)\)，另关 \(b\) 后令 \(K=C(h), S=K\cup L\)，取
\[
 I_b=1_{E'(h,c;A)\ \text{off }b}\,1_{j\notin S},\qquad
 s_b=(B(c),j,\{c\},S),\qquad
 (\mathcal T V)_s=p\sum_b\mathbb E_B[I_b V_{s_b}].
\]
禁边的 \(I_b=0\)。出口列取 \(U_s(c,i)=\mathbb E_B I_{(c,c-e_i)}\)。这里列 \(i\) 的实际步长为 **\(-e_i\)**。首条合格枢轴之前的事件正是 \(E'(h,c;A)\)。探索 \(K\) 后，外部独立连接须避开 \(S\)。先删 \(B(c)\) 再减去通过 \(S\) 的部分，得到 P (R) 的
\[
 P_s(X)=Z_s(X)+p\sum_{c,i}U_s(c,i)t^c(c-e_i,X)-(\mathcal T P)_s(X).
\]
下一次并入新簇的删点只有 \(c\)。固定亚临界 \(p\) 时由[正文所用的尖锐性结论](../triangle-paper/criterion.tex)有 \(\chi=\sum t<\infty\)，每层出口数的期望至多 \(n\chi\)，故可先迭代任意有限次。

令 \(Z_r=\mathcal T^r Z,U_r=\mathcal T^r U\)。普通初态为 \(o=(\varnothing,0,\varnothing,\{0\})\)。记 \(\epsilon_p\) 为删单边后的邻点绕行概率，\(\mu=p(1-\epsilon_p)\)。从 \(Z_r^o,U_r^o(\cdot,i)\) 分别减去 \(1_{r=0}\delta_0,1_{r=0}(1-\epsilon_p)\delta_0\)，再分别乘 \(1,p/\mu\)，得到 \(\Xi_r,\Psi_{r,i}\)。对 \(e=e_h\)，令 \(b_*=\{0,e\},\ a_h=(\{b_*\},0,\varnothing,\{e\})\)，在删 \(b_*\) 的配置中取 \(K_*=C(0)\)，置
\[
 D_e V=p\mathbb E_{\{b_*\}}[1_{e\notin K_*}V_{(B(0),e,\{0\},K_*)}].
\]
按关掉 \(b_*\) 后是否仍连通分拆，P (D) 给出
\[
 t-t^e(0,\cdot)=P_{a_h}+\mu t^0(e,\cdot)-D_eP.
\]
第一支初态只删单边。第二支第一次内层删原点整颗星，\(D_e\) 已含首切的 \(p\)。按总阶取非负系数
\[
 \Xi^d_{r,h}=Z_r^{a_h}+1_{r\ge1}D_e Z_{r-1},\qquad
 \Pi_{r,hi}=p\big[U_r^{a_h}(\cdot,i)+1_{r\ge1}D_e U_{r-1}(\cdot,i)\big].
\]
两项的符号同为 \((-1)^r\)。截到总阶 \(m\) 时，写 \(R_m=(-1)^{m+1}\mathcal T^{m+1}P,R_{-1}=P\)，方向余项为 \(R_m^{a_h}-D_eR_{m-1}\)，包括 \(m=0\) 的 \(-D_eP\)。

固定末层以前的配置，在末层同一配置中比较全部出口。若 \(I_b=1\)，恢复 \(b\) 至多给入口簇接一个外部分支，到尾点的简单路及其枢轴不变。于是所有有效出口都要求同一个 \(E'\)。剥离普通常数后，能贡献的末路非空，沿其最后一条边逆行的出口必败，因为关掉该边后前缀仍可达倒数第二点。积分得逐阶逐个物理终点的
\[
 \begin{aligned}
 \mu\Psi_{r,i}&\le p\Xi_r,&\mu\sum_i\Psi_{r,i}&\le17p\Xi_r,\\
 \Pi_{r,hi}&\le p\Xi^d_{r,h},&\sum_i\Pi_{r,hi}&\le17p\Xi^d_{r,h}.
 \end{aligned}                                                               \tag{3}
\]

### 2. 给绝对坐标核添上位移

用 \(\Delta(x)\) 表示双连接概率，\(\Delta(0)=1\)。\(\Gamma(u,Z,c)\) 要求三对端点间各有一条开路，\(\Box(u,Z,b,c)\) 要求 \((u,Z),(u,b),(Z,c),(b,c)\) 各有一条开路。每份清单都要求边两两不交，允许空路，重复的非空要求保留重数。取全图事件概率。写 \(a_+=t-\delta_0\)。

输入点对 \((a,w)\) 为上次切尾及附加臂的起点。头为 \(a+\omega\)，\(|\omega|=1\)。平移 \(-a\)，此后本步坐标均相对 \(a\)，输入差为 \(v=w-a\)。输出点对为 \((c,b)\)，差为 \(r=b-c\)。置 \(Z=\xi+k\)。对每一 \(\omega,\xi,k\) 取公共权及位移
\[
 p\,1_{Z\notin\{0,\omega\}} t(v-Z)t(\xi-\omega)t(k),\qquad L=\xi+(k-v)/2.           \tag{4}
\]
下表每行再乘第三列除以 \(t(k)>0\)，把最后一列加到 \(L\)。求和遍及全部未固定格点变量。前三行置 \(s=c-b\)，输出差 \(-s\)。末行的 \(X\) 为本步相对终点。

| 分支 | 坐标 | 分子 | 附加位移 |
|---|---|---|---|
| I | \(b=\xi,\ c=b+s\) | \(1_{s=k}t(k)\) | \(0\) |
| D | \(b=\xi,\ c=b+s,\ u=b+j\) | \(1_{s\ne k}a_+(j)\Gamma(j,k,s)\) | \((s-k)/2\) |
| E | \(u=\xi,\ b=\xi+q',\ c=b+s\) | \(1_{q'\ne k-s}\Box(0,k,q',q'+s)\) | \(q'+(s-k)/2\) |
| 末端 | \(u=\xi,\ X=\xi+x\) | \(\Gamma(0,k,x)\) | \(x-k/2\) |

这些行恰好重建 P (7)。例如 D 行给 \(p\,t(v-Z)t(b-\omega)a_+(u-b)\Gamma(u,Z,c)\)，保留 \(Z\ne c,u\ne b\)。E 行保留 \(Z\ne c\)。两行的总位移和 I 行一样为 \((b+c-v)/2\)。末端给
\[
 K_\omega(v,X)=p\sum_{Z\notin\{0,\omega\},u}t(v-Z)t(u-\omega)\Gamma(u,Z,X),
 \qquad \text{位移 } X-v/2.
\]

在 \(\tfrac12\mathbb Z^9\) 上，把每项权乘以总位移处的 Dirac 质量。前三行求和得矩阵 \(\mathsf M_\omega(v,r)\)，末行得列 \(\mathsf h_\omega(v)=\sum_X K_\omega(v,X)\delta_{X-v/2}\)。另取矩阵
\[
 \boxed{\mathsf C_\omega(v,r)=1_{r\ne0}K_\omega(v,-r)\,\delta_{(-r-v)/2}},\qquad
 \mathsf T_\omega=\mathsf M_\omega+\mathsf C_\omega.
\]
若下一层要求的接触在 \(K\cup\{a\}\) 中却不在 \(K\)，它只能是 \(a\)。本层用末端证据到 \(c\ne0\)，传出点对 \((c,0)\)。故 \(r=-c\)，位移为 **\((c-v)/2\)**。精确匹配该单点的指标在下一层用 \(1_{y=a}\le t(y-a)\) 放宽。这里没有要求从删点图走到 \(a\)。每次出现该情形都可重复此操作。以下省略下标 \(\omega\) 表示对头求和。

### 3. 逐终点正支配和矩的合成

对源权 \(S(c,b)\) 和参考点 \(o'\)，定义行测度
\[
 [S]_{o'}(v)=\sum_{b-c=v} S(c,b)\delta_{(b+c)/2-o'}.
\]
取 \(\epsilon\ge\epsilon_p\) 为第 4 节的统一上界，取
\[
 \begin{aligned}
 S(c,b)&=\Gamma(0,c,b),& S_1^e(c,b)&=\epsilon\Gamma(e,c,b),\\
 S_2^e(c,b)&=\Delta(c-e)r_e(b),&
 r_e(b)&=\epsilon1_{b=0}+1_{b\notin\{0,e\}}t(b)t(b-e).
 \end{aligned}
\]
矩阵乘法对差指标求和，条目之间作测度卷积。以 \(\iota\) 表示只在差 0 放置 \(\delta_0\) 的行。令
\[
 \mathsf F_0^e=\iota\mathsf h_e,\qquad
 \mathsf F_j^e=\iota\mathsf T_e\mathsf T^{j-1}\mathsf h\quad(j\ge1).
\]
对 \(j\ge0\) 有如下正测度序
\[
 \boxed{\begin{aligned}
 \sum_X\Xi_{j+1}(X)\delta_X&\le [S]_0\mathsf T^j\mathsf h,\\
 \sum_X\Xi^d_{j+1,h}(X)\delta_{X-e}&\le
 [S_1^e+S_2^e]_e\mathsf T^j\mathsf h+\delta_{-e}*\mathsf F_j^e.
 \end{aligned}}                                                              \tag{5}
\]

为核对 (5) 的概率内容，固定切边序列，每层使用独立配置。按 P §3，从末层向前选接触。若本层尾 \(c\) 在通过集内，取 \(Z=c\) 并在通往 \(c\) 的路上接下一臂，得到 I。否则，进入最后无桥分支的桥不合格，存在到其尾且避开通过集的前缀。续过此桥，记到达点为 \(u\)，没有桥时取入口。末分支两条边不交的 \(u,c\) 路都须碰通过集。由下一接触走至路径并集的首次交点 \(b\)，若在 \(u\) 之前就切开前缀得 D。其余情形把经过 \(b\) 的末路切开，在另一条上选 \(Z\) 得 E。末端或回传只需前缀及切开一条末路的三角证据。入口不在通过集，旧切尾在本层已删，故 \(Z\notin\{0,\omega\}\)。附加臂的代价移至下层的 \(t(v-Z)\)，每条只付一次。

普通源没有枢轴。第一方向支的每条路均过 \(e\)，后段没有共同桥。臂接后段给 \(S_1^e\)，接前段并保留后段双连接给 \(S_2^e\)。第二支只需外簇含首接触 \(Z\)，代价至多 \(t(Z)\)，故从 \((0,0)\) 固定头 \(e\) 起步，首次回传也在 \(\mathsf T_e\) 内。对所有确定标签取并，在各层仅对递增的边不交路径证据使用 BK，放宽删边限制后得到 P (8)、(9)。用 \(\epsilon\) 替换整份源权中的 \(\epsilon_p\)。两行每项恰有 \(j+1\) 个 \(p\)，包括 \(\mathsf F_0^e\) 的固定头末端。

再核对其右端。给定绝对中点 \(m'\) 和差 \(v\)，输入为 \((m'-v/2,m'+v/2)\)。表中每个原子带着其局部求和标签，逐步恢复绝对坐标，再取标签的边际，正好得到上述卷积。相邻中点抵消，总位移为 \(X-o'\)，故最终支集在整数格。给定 \(X\) 时只有总和等于该位移的项参与。由此得到 (5) 对每个单点的支配。

定义 \(m_0,m_1,m_2\) 为质量、**向量**一阶矩及长度平方矩，逐条目取矩。对两正测度有
\[
 m_2(\nu*\eta)=m_2(\nu)m_0(\eta)+2m_1(\nu)\cdot m_1(\eta)+m_0(\nu)m_2(\eta).      \tag{6}
\]
先对 (5) 两边积分非负权，再在右端用 (6)。求和全部终点后，固定差序列即可逐层积分。单个内积可能变号，不能对它单独使用支配。固定阶的非负平方项可由 Tonelli 先算，以下有限上界及 \(2|u\cdot v|\le |u|^2+|v|^2\) 保证内积绝对可积。

### 4. 从同一组条目取零矩和二矩

记 \(T=m_0(\mathsf T),M=m_0(\mathsf M),C_r=m_0(\mathsf C),h=m_0(\mathsf h)\)，\(T_i=m_i(\mathsf T),h_i=m_i(\mathsf h)\)（此处 \(i=1,2\)）。置 \(J(k)=\sum_x\Gamma(0,k,x),\ C=D*t*t,\ b_D=D*t\)。在 (4) 中减掉 \(\xi=-k,\omega-k\) 两个不同位置，得
\[
 \begin{aligned}
 G(v,k)&=np\,t(k)[C(v-k)-t(v)b_D(k)-b_D(v)t(k)],\\
 t(k)B_D(k,s)&=1_{k\ne s}\sum_j a_+(j)\Gamma(j,k,s),\\
 t(k)B_E(k,s)&=\sum_{q'\ne k-s}\Box(0,k,q',q'+s),\\
 M&=G(I+B_D+B_E)R_0,\quad h=G(J/t),\quad T=M+C_r,\quad C_r\mathbf1\le h.              \tag{7}
 \end{aligned}
\]
这里 \(R_0\) 是取负反射，来自输出差 \(-s\)。\(G,B_D,B_E\) 在权 \(t\) 下各自对称并与反射交换。对 E 行，平移 \(-q'\) 交换两对端点，参数变成 \(-q'\)。故 \(MG=GM^*\)，这里只对连通部分作该交换。

**无权输入的来源。** 取 \(B_j\) 为非回退计数，\(H_s=\sum_{j=1}^{15}P^j B_j,\ Q=P^{16}B_{16}\)。按简单路的前 16 步分拆，\(a_+\le H_s+Q*t\)。绕行删掉 \(zD\) 的短项。对每项 \(D^{*b}*H_s^{*(r-i)}*Q^{*i}*t^{*i}\) 及其绕行版本，\(1\le i\le r\le4\)，一般参数用 \(0\le f\le1.30/g\)。在 \(p_I\) 则先在非负空间卷积中替换 \(t\le(16/17)G_1\)，\(G_1=\sum_{k\ge0}D^{*k}\)，再用替换核的变换 \((16/17)/g\)。U §1 的非回退生成式给出该空间序，\(g^{-i}\) 在九维可积。U §3 中 \(\int f^3,\int\widehat D^{\,2}f^3\) 都是正空间卷积，\(\int|f-1|^3\) 用 \(a_+^{*3}(0)\) 和 \(a_+^{*2}(0)\) 控制。所用 \(f\ge(1-p)^{18}\) 来自簇连接矩阵抽掉单点簇后仍半正定。四次项只用 \(a_+^{*4}(0)\)。因此起点没有用到待证的频率界。

取[空间审计记录](../outputs/nine-space-audit-2026-12-16.json) `profile` 中 `origin,nearest,rest` 为 U 的 \(d_i,e_i,r_i\) 三列上界，`far1,qa,A0,A4,remote` 分别为 \(f_1,Q_a,A_0,A_4,R_{\rm long}\)。表中的 \(e_i\) 在此只表示数值。按 U §§3–4 原式重算
\[
 \epsilon=d_1-P,\quad A_i=P+(1-P)\epsilon,\quad m_\Delta=z\epsilon+R_{\rm long}/2,
 \quad M_0=1+m_\Delta,\quad A=M_0+2m_\Delta+A_0.
\]
这里 \(A_i\) 为邻点上界，\(m_\Delta\) 控制 \(\sum_{x\ne0}\Delta(x)\)，\(A\) 控制 \(\sum J\)。分别有 \(G\mathbf1\le\alpha,M\mathbf1\le q,h\le H,T\mathbf1\le\rho=q+H\)。令 \(f_j=T^jh,u_0=J/t,u_{j+1}=M^*u_j+H\rho^j u_0\)。由 (7) 及 \(C_rf_j\le H\rho^j h\) 归纳，得
\[
 f_j\le H\rho^j,\qquad f_j\le Gu_j,\qquad \sum t u_j\le A\rho^j.
\]
从而 \(\sum tf_j\le\alpha A\rho^j\)，\(\sup_y\sum_v t(v-y)f_j(v)\le z(C_s+C_a)A\rho^j\)，其中 \(C_s,C_a\) 分别控制 \(C,C*a_+\)。这给 M (6) 的全部后缀界。

**回传和反射。** 令 \(V,V^{\rm raw}\) 是 \(\Gamma(0,k,x)\) 对 \(x-k/2,x\) 的平方积分。按 M (8)，若 \(w_\Delta(x)=|x|^2\Delta(x)\)，则
\[
 V\le Q_\Delta\delta_0+w_\Delta/2+V_t a_+,\qquad
 V^{\rm raw}\le Q_\Delta\delta_0+w_\Delta+Q_+ a_+,
\]
其中 \(\sum w_\Delta\le Q_\Delta=\binom{18}{2}P^2\cdot .0732\)。回传在 \(Z\) 处分开 \(c-v=(Z-v)+(c-Z)\)，放宽限制并利用 \(x\mapsto k-x\) 后，两段的平方积分至多为 \(np(D*W_p*J)(v)\) 和 \(np(C*V^{\rm raw})(v)\)。由 Minkowski，
\[
 m_2(\mathsf C)\mathbf1\le K_2=\tfrac z4(\sqrt{.139A}+\sqrt{2C_sQ_\Delta+C_aQ_+})^2,
 \qquad \|m_1(\mathsf C)\|_{\rm row}\le\sqrt{HK_2}.
\]
故回传对 \(T_2 f_j\) 的贡献至多为 \(K_2H\rho^j\)。E 行在固定桥、\(k,s\) 下由 \(q'\mapsto k-s-q'\) 保持四路概率和输出差，内部位移反号。排除 \(q'=k-s\) 留下的未配原子是 \(q'=0,k\ne s\)，分子 \(\Gamma(0,k,s)\)。平方仍取整个 E 行。源 \([S]_0\) 在差 \(v\) 处以 \(x=-c\) 表示，权为 \(\Gamma(0,v,x)\)，位移为 \(v/2-x\)，所以三个矩恰为 \(J,0,V\)。这也给出末端内部的一阶抵消。

至此 (4)、表中各行及回传逐原子等于 M §§1–3 所标记的核。应用 M (9)–(15)、§3.3 的四次卷积估计，得到
\[
 h_2\le H_2,\quad T_2 f_j\le K\rho^j,\quad
 \|h_1\|_\infty\le j_h,\quad \|T_1\|_{\rm row}\le j_T.
\]
行范数为先在同一输出差取向量积分，再将各向量的模求和并取输入上确界。记 \(X_\times=j_Tj_h,Y_\times=j_T^2H\)。按 (6) 展开普通项，源交叉项为零。两个异层标记之间插入质量核 \(T\) 的相应幂。中间层与末端配对有 \(j\) 项，两中间层配对有 \(\binom j2\) 项。由 \(\langle V,f_j\rangle\le(3Q_\Delta H/2+V_t\alpha A)\rho^j\)，质量、二阶矩分别至多为
\[
 \begin{aligned}
 M_j&=AH\rho^j,\\
 S_j&=(AH_2+3Q_\Delta H/2+V_t\alpha A)\rho^j
       +Aj(K+2X_\times)\rho^{j-1}+Aj(j-1)Y_\times\rho^{j-2}.                     \tag{8}
 \end{aligned}
\]

对第一方向支，\([S_1^e]_e=\epsilon [S]_0\)。有 \(\sum r_e\le\epsilon+d_2\) 及 \(\sum |b-e|^2r_e(b)=\epsilon+W_p(e)-t(e)\)。由于 \(\sum_c(c-e)\Delta(c-e)=0\)，源 \([S_2^e]_e\) 的质量、二阶矩至多为
\[
 c_0=M_0(\epsilon+d_2),\qquad a_2=[(\epsilon+d_2)Q_\Delta+M_0(\epsilon+Q_N)]/4,
 \quad Q_N=.138-\big[1-(1-p_I)(1-p_I^3)^{16}\big].
\]
对第二支，\(\sum_e\mathsf F_j^e=\iota\mathsf T^j\mathsf h\)。带符号置换在头上传递，故固定头的质量和**关于原点**的平方积分各占总和的 \(1/n\)。逐终点无此结论。最后平移 \(-e\) 用 Minkowski。类似地，把全链上的源、中间各步及末端位移的 \(L^2\) 范数相加，得方向两矩界
\[
 \begin{aligned}
 M_j^d&=\epsilon M_j+(c_0+1/n)H\rho^j,\\
 S_j^d&=\epsilon S_j+\rho^j(\sqrt{a_2 H}+\sqrt{c_0H_2}+j\sqrt{c_0K/\rho})^2
       +\frac{\rho^j}{n}(\sqrt H+\sqrt{H_2}+j\sqrt{K/\rho})^2 .                 \tag{9}
 \end{aligned}
\]
零阶由 \(\Xi_0(X)=1_{X\ne0}\Delta(X)\)、\(\Xi^d_{0,h}(X)\le\epsilon\Delta(X-e_h)\) 分别取 \((m_\Delta,Q_\Delta),(\epsilon M_0,\epsilon Q_\Delta)\)。

### 5. 先消去切边余项，再按末次插入配对

由 (8)、(9) 及零阶，任一方向的总质量至多为
\[
 r_0=\epsilon\big(M_0+AH/(1-\rho)\big)+(c_0+1/n)H/(1-\rho).
\]
下文有限比较给 \(\rho<.227661075,r_0<.009978280,\kappa=17P r_0/(1-P)<.010827495\)。对 \(m\ge1\)，用 P (4) 将普通与方向余项的 \(\ell^1\) 范数分别控制在 \(\chi\mu\sum_i\|\Psi_{m,i}\|_1\)、\(\chi\sum_i\|\Pi_{m,hi}\|_1\) 内，按 (3) 均趋于零。这里不需要 \(\chi\) 对整个窗口有一致上界。

不带阶数的系数取交替和。令 \(\tau^i(X)=t^{e_i}(0,X)\)，\(u_i=e^{-\mathrm i\theta\cdot e_i}\widehat\tau^i\)，\(D_{\rm ph}=\operatorname{diag}(e^{\mathrm i\theta\cdot e_i})\)，\(J_0\) 交换相反方向。删点平移给出
\[
 t^c(c-e_i,X)=\tau^i(X-c+e_i),\qquad t^0(e_h,X)=\tau^{-h}(X-e_h).
\]
后者的变换是 \(u_{-h}\)。因而
\[
 f=1+\widehat\Xi+\mu(\mathbf1^T+\widehat\Psi^T)u,\qquad
 (D_{\rm ph}+\mu J_0+\widehat\Pi)u=f\mathbf1-\widehat\Xi^d.                     \tag{10}
\]
置 \(G_f=(D_{\rm ph}^{-1}-\mu J_0)/(1-\mu^2)\)，由 \(D_{\rm ph}J_0=J_0D_{\rm ph}^{-1}\) 知它为自由逆。令 \(L_f=-G_fD_{\rm ph},X_c=D_{\rm ph}^{-1}\widehat\Xi^d,\Pi_c=D_{\rm ph}^{-1}\widehat\Pi\)。后两者对行 \(h\) 同作 \(y\mapsto y-e_h\)。\(L_f\) 的空间核为
\[
 (L_f)_{ih}=\frac{-1_{h=i}\delta_0+\mu1_{h=-i}\delta_{e_h}}{1-\mu^2}.
\]
每个原子保留正负标签，卷积乘标签。两标签质量相加后取最大绝对行和，由 (3) 得 \(\|L_f\Pi_c\|_{\rm lab}\le\kappa<1\)。下面只求 (10) 中极限矩阵的逆。

在空间记号下从 \(A_{[0]}=\Psi^T,B_{[0]}=\Xi\) 同步递推
\[
 A_{[l+1]}=\Psi^T+(\mathbf1^T+A_{[l]})L_f\Pi_c,\qquad
 B_{[l+1]}=\Xi+\mu(\mathbf1^T+A_{[l]})L_fX_c .
\]
固定共同前缀的终点 \(x\)、列 \(i\) 和标签，及末阶 \(r\)、物理终点 \(y\)。两式在 \(h=i\) 时同到 \(x+y-e_i\)，同乘标签 \((-1)^{r+1}\)。在 \(h=-i\) 时同到 \(x+y\)，同乘 \((-1)^r\)。前缀与自由逆的系数模相同，最后只须比较 \(\Pi_{r,hi'}(y)\) 与 \(\mu\Xi^d_{r,h}(y)\)。按 (3)，对每个标签 \(\sigma\) 和终点均有
\[
 \mu A_{[l]}^\sigma(x,i')\le p B_{[l]}^\sigma(x),\qquad
 \mu\sum_{i'}A_{[l]}^\sigma(x,i')\le17p B_{[l]}^\sigma(x).                     \tag{11}
\]
每组非负项随 \(l\) 单调增加，收缩界给绝对收敛，故 (11) 对极限 \(A_*,B_*\) 成立。还原符号并取变换后，\(\mathbf1^T+A_*=(\mathbf1^T+\widehat\Psi^T)(I-L_f\Pi_c)^{-1}\)，由 (10) 得
\[
 N=1+B_*,\qquad F=\mu(\mathbf1^T+A_*)G_f\mathbf1,\qquad (1-F)f=N.             \tag{12}
\]
所有标签的系数在空间及方向同时作带符号置换时协变，故标量核实、偶且立方对称。

### 6. 不经有符号减法的矩上界

将 (8)、(9) 的 \(j\) 奇数放入正组，偶数放入负组，零阶加到正组。各组以 \((m_0,\sqrt{m_0m_2},m_2)\) 控制质量、**绝对**一阶矩、二阶矩，得普通和方向上界 \(b,d_*\)。方向按 \(X-e_h\) 计矩。三元组乘法为 \((a\odot b)_i=\sum_{j=0}^i\binom ij a_j b_{i-j}\)，按标签乘积归组。它由三角不等式控制卷积的绝对矩。取
\[
 \ell=(1-P^2)^{-1},\qquad k_+=P\ell(1,1,1),\quad k_-=\ell(1,0,0),\qquad Y=k\odot d_* .
\]
\(Y\) 控制 \(L_fX_c\) 的任一行。用 (11) 先收前缀行和，\(B_{[l]}\) 的实际分组矩 \(B^{[l]}\) 满足
\[
 B^{[0]}\le b,\qquad B^{[l+1]}\le b+zY+17P B^{[l]}\odot Y .                    \tag{13}
\]
此处 \(zY\) 来自常数行，另一项的 \(\mu\) 与 (11) 的分母抵消。下列数为精确有理数，列内使用普通矩，第三列未除以 2。

| \(U\) | 质量 | 绝对一阶矩 | 二阶矩 |
|---|---:|---:|---:|
| \(+\) | .030005466 | .081466488 | .224363381 |
| \(-\) | .051383691 | .110886824 | .243939499 |

按第 8 节复算，\(U-b-zY-17P U\odot Y\) 的六个分量都大于 \(1.61\cdot10^{-9}\)。故对 (13) 归纳再单调取极限即可。记 \((m_*,u_*,s_*)=U_++U_-\)。由 (11)、(12) 得
\[
 N\ge1-m_*,\qquad M_2(N)\le s_*,\qquad
 M_2(F)\le\ell[z+17P(m_*+2u_*+(1+P)s_*)].                                  \tag{14}
\]
最后一式用到 \((G_f\mathbf1)_i=(e^{-\mathrm i\theta\cdot e_i}-\mu)/(1-\mu^2)\)。代入即为引理开头的三个界。

### 7. 频率比较、空间输出和起点

置 \(y=1.299,\delta=.54,\mu_L=p_I(1-\epsilon)\)。有 \(\mu_L\le\mu\le P,\ 17P m_*<18\mu_L\)。由 (11) 和对称性，零频行 \(A_*(0)=\psi\mathbf1^T\) 满足 \(18|\psi|\le17pm_*/\mu<18\)。因此
\[
 D_0=1-F(0)=N(0)/\chi\in(0,1),\qquad F(0)=18\mu(1+\psi)/(1+\mu).
\]
在 \(0<g\le\delta\)，分出零频行，得
\[
 \frac{1-F(\theta)}g=
 \frac{D_0}g+\frac{1-D_0}{1-\mu}
 -\frac\mu g[A_*(\theta)-A_*(0)]G_f(\theta)\mathbf1 .
\]
前两项之和至少 \((1-\mu_L)^{-1}\)。对 \(B_*^\sigma(x)>0\) 的每个终点和标签，置 \(\lambda_i=\mu A_*^\sigma(x,i)/(pB_*^\sigma(x))\)。由 (11)，\(0\le\lambda_i\le1,\sum\lambda_i\le17\)。零质量处整行为零。将 \(\lambda\) 分解为至多含 17 个方向的集合指标的凸组合。确实，两个分数坐标可反向扰动，只有一个分数坐标时总和约束不紧，故顶点都是整数。

令 \(\theta'\) 为 \(\theta\) 的均匀带符号置换。对整个 \(N-y(1-F)/g\) 同时平均。按频率节记号，对任一分出的集合 \(I\) 令
\[
 w=e^{\mathrm i\theta'\cdot x},\qquad X=(1-\mathbb Ew)/g,\qquad
 H_I=g^{-1}\operatorname{Re}\mathbb E\big[(w-1)\sum_{i\in I}(e^{-\mathrm i\theta'\cdot e_i}-\mu)\big].
\]
每单位正负组质量的贡献恰为 \(1-gX+aH_I\) 和 \(-1+gX-aH_I\)，其中 \(a=yp/(1-\mu^2)\)。取 \(0\le X\le |x|^2\)，正组去掉 \(-gX\)，即得 `low-in`。按正文符号可取
\[
 m\le\mu_L,\quad A_{\rm ph}\ge yP\ell,\quad B_{\rm ph}\le(1-\mu_L)^{-1},\quad
 N_b\ge1+U_{+,0},\quad E\ge U_{+,0},\quad S\ge U_{-,2}.
\]
这里 \(U_{\pm,i}\) 为第 6 节两行的第 \(i\) 阶矩。所有和由 (11)、(14) 前的绝对矩界控制。对 \(g\ge\delta\)，自由项 \(18\mu(1-g-\mu)/(1-\mu^2)\) 先以 \(1-g-m\) 放宽括号，再根据正负选择系数上界或下界。故
\[
 1-F\ge 1-\max_{r'\in\{z\ell,18m\}}r'(1-g-m)-17P m_* /(1-P),\qquad N\le1+m_*.
\]
即 `high-in`。正文九维行向安全方向取整，低、高频余量分别大于 \(.027749,.035027\)。由 \(1-F=N/f>0\) 得 \(gf\le y\)，在 \(g=0\) 直接用 \(\chi<\infty\)。

现在 (12)、(14) 和 \(0\le gf\le1.299\) 满足 W §2 的全部标量条件 \((L,m_0,u,v)=(1.30,.90,.70,2.40)\)。用 W §1 的原式五类估计得到 (2)，无需轴距二的额外反射改进。远区使用 W §5 在 \(\theta,\theta+\pi\mathbf1\) 间对乘了八像平均模平方的积分配对，未要求未配对的多项式逐点支配。这里才调用加权空间输出。

还须验证进入 (1) 的第一步。在已有入方向的 17 种续步选择下，每四步非回退续接至少排除一个方形回路，故自避路增长率至多为 \((17^4-1)^{1/4}<17\)，于是 \(p_I<p_c\)。U §§1–2 由非回退和得 \(t_{p_I}\le(16/17)G_1\)，进而
\[
 W_{p_I}(x)\le\frac{(16/17)^2}{3}\big[G_1^{*3}(x)+(|x|^2-1)G_1^{*2}(x)\big].
\]
原点与单位点右侧均小于 \(.113824\)，其余点由 U §2 的坐标递降和 11 个代表小于 \(.050894\)。这给 (1) 的空间部分。第 4 节已允许起点用空间替换，故此时不需要 \(\sup gf\le1.30\)。先推出 (2)，以后只用 (1) 的联合闭约束。

任取窗口内紧初段，上端点记作 \(p'\)。由 \(\chi(p')<\infty\) 选整数 \(R\ge1\) 使 \(a_R=\sum_{|y|_1=R}t_{p'}(y)<1\)。设 \(T(m)=\sum_{|x|_1\ge m}t_{p'}(x)\)。把简单开路在首次到达该球面的地方分开，BK 给出
\[
 T(m+R)\le\sum_{|y|_1=R}t_{p'}(y)\sum_{|x|_1\ge m+R}t_{p'}(x-y)\le a_R T(m).
\]
故 \(\sum_x(1+|x|^2)t_{p'}(x)<\infty\)。逐点连接概率由有限盒逼近，误差一致受上端点到盒边界的连接概率控制。故 \(t\) 在带此权的 \(\ell^1\) 中连续，六个上确界连续。闭约束成立时 (2) 给出严格内点，故整个初段满足约束。任取初段即覆盖所需窗口。最后 U (5) 给出
\[
 (D*t^{*3})(0)\le3 A_i+3 d_2+d_3<.365189.
\]
这一步不以 \(p_c>P\) 或 \(p_c\le P\) 为前提。证毕。

## 8. 有限比较与证据范围

[复算程序](nine-gluing-2026-12-16.py)和[记录](../outputs/nine-gluing-2026-12-16.json)对应上述引理。项目根目录执行 `python3 -B proofs/nine-gluing-2026-12-16.py` 可核对。程序用有理数，从 `profile` 原始上界重算 U 和 M 的常数。它直接验算 (13) 的六条正系数不等式，并把结论与[原配对审计](../outputs/nine-paired-audit-2026-12-16.json)的 `original` 交叉核对。记录中上下界按 \(10^{-15}\) 为单位存整数，`exact_rational_rows` 单列有理数。

* **数值衔接。** U 的展示表来自另一版前缀计算。这里统一使用 `audit-nine-space` 的长度 16 前缀及同一份 \(A_4\le2.315708971026300\)，未混用 `third_only`。在该程序中 `D=H-1, Dr=D-z*x` 对应 \(H_s,H_s-zD\)，纯短项在一范数 1 至 6 精算，7、8 用空间 Green 上界。长项对偶、奇多项式分别验证 Bernstein 下界 \(-10^{-8}\)，以 \(4\cdot10^{-8}\) 补足绝对值上界。返回递推向上取整，步数 \(2K\)，\(K=102400\)，误差扣除 \((2K+4)^{j+1}10^{-43}\)，尾界用 U 末节的各 \(2+i/K\le2+j/K\)。这实现 U (2) 的同一估计，短程空间 Green 截至 180 步。`profile` 在计算加权输出前生成。程序中的 `pmax` 与后续空间输出断言都不进入本引理的前缀输入。
* **同一组界。** \(q<.191639835,H<.036021240,H_2<.111797536,K_2<.087577048,K<.053260122\)，\(j_T<.310784575,j_h<.020935453\)。程序直接检验 \(.0732^2<2 A_i^2\) 和 \(Q_N<h_b\)，从而 M 的 \(U_i=A_i\)，桥的 \((0,0)\) 例外费为零。\(j\) 的奇偶和对 \((1-x)^{-1}, x(1-x)^{-2},2x^2(1-x)^{-3}\) 在 \(x=\pm\rho\) 取半和、半差，分别求 \(1,j,j(j-1)\) 的级数。根号和立方根在 \(10^{-18}\) 网格向上取整。六项余量的向下取整值按 \(10^{-15}\) 计为 \((1611641,2456896,3329015)\)、\((1746450,2699792,2660474)\)。
* **独立性和限度。** 本次另将 `audit-nine-space`、`audit-nine-paired` 的写出重定向到内存，两份结果均与归档逐字节相同。新程序检查三份输入的摘要及正文比较值。事件覆盖用 P §§1–4 的路径证明，局部矩和空间估计用上述解析引理。有限复算只检验有理不等式，未形式化验证无限格上的概率论。结论止于九维窗口输入，未复审临界端点定理及指数推论，未改正文或原证书。
