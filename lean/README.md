# 高维渗流的 Lean 4 验证

工程使用 Lean 4.34.1 和 `lake-manifest.json` 固定的 mathlib。基础入口 [LatticeApplication](PercolationIR/LatticeApplication.lean) 中的 `nine_triangle` 和 `ten_triangle` 直接使用最近邻独立 Bernoulli 键渗流。模型由格点、无向边、乘积概率、原点簇和全格连接事件定义。`critical` 是渗流概率为正的参数在 $[0,1]$ 中的下确界。

这两个定理各保留 `AnalyticWindow`，结构中有五个字段。随机游走回返和已由 Lean 内核核验。它们推出临界三角界、临界参数上界、易感性的双边比较和 $\gamma=1$。`nine_lattice` 与 `ten_lattice` 现在仅用同一窗口，推出全部三个指数和临界时所有簇几乎处处有限。[相对熵和二阶矩证明](../proofs/tilt-2026-12-17.md)已消去 `Published` 输入。

### 三项渗流输入与确定性证书

[RowWindow](PercolationIR/RowWindow.lean) 的 `nine` 和 `ten` 是最新的分层入口。`Bootstrap` 保留 `initial`、`columns`、`spatial` 三项实际渗流估计。独立的 `Rows` 前提要求三个加权回返和的双边区间、整个 $[-1,1]$ 上的多项式控制，以及三个最终有理数预算。[独立接口核读](../work/icm-goal-2026-12-16/rowwindow-scope9.md)确认上述具体证书尚未全部由 Lean 内核构造，三个实际模型输入也尚未全部证明。

[PrefixEnvelope8](PercolationIR/PrefixEnvelope8.lean) 已证明 Green 积分与二项式加权游走回返和的恒等式，以及 `Rows` 到前缀卷积幂界和真实 Fourier 积分的传递。[OrbitAverage8](PercolationIR/OrbitAverage8.lean) 已验证同一个带符号置换群作用下的联合矩。整个工程的 1335 条公开定理包含条件定理，其数量不能用于判断九、十维是否已获无条件证明。

### 与英文稿第 7 节的对应

此前的入口 [PhysicalWindow](PercolationIR/PhysicalWindow.lean) 的 `nine`、`ten` 是以 `Inputs` 为前提的条件定理。它们不要求直接提供逐频相位不等式，也不要求提供每个方向的 Fourier 积分界。

1. `initial` 与 `spatial` 仍为实际模型的两个空间估计。前者是起点，后者需要相对所有指定格点一致的正余量。
2. `columns` 要求在每个合格参数先固定 $\mu$ 及两组物理列，给出质量上界、负组二阶矩上界和全频标量方程。[OrbitPhase7](PercolationIR/OrbitPhase7.lean) 中 `Columns.A` 对应正文的 $\mu A_*^\pm$，不能再乘一次 $\mu$。`Columns.physical_representation` 已从这些输入推导配对表示，包括分数出口的联合相位比较。空间微分还须控制正组二阶矩。
3. `powers` 给出 16 步空间上界核在一个固定邻点的前三个卷积幂上界。九维为 $(.06541305,.02838761,.08476043)$，十维为 $(.05818372,.02092135,.04640206)$。[PrefixWindow](PercolationIR/PrefixWindow.lean) 扣去二次卷积的两个端点并组合三次界。`PhysicalWindow.integral_transport` 使用真实格点连通核的对称性，`one_neighbour` 将结论传到所有方向。没有假设前缀核的 Fourier 变换逐点保序。

`PhysicalWindow.toPaired` 连接下面的接口。它既不从逐频相位推导空间微分，也没有在 Lean 中证明以上实际列、空间界及前缀幂界。

[PairedWindow](PercolationIR/PairedWindow.lean) 的 `nine` 和 `ten` 用 `Inputs` 推出两维的 `Conclusion`。四个字段分别是起点空间约束 `initial`、含相位关系和矩界的配对表示 `paired`、得到更强红外界后的空间一致改进 `spatial`，以及二次和三次积分界 `integrals`。后二项要求的假设不同。积分界只用亚临界窗口和闭红外界，空间改进另有空间闭约束。十维的空间约束只对欧氏距离大于 1 的点使用。

[PairedGain](PercolationIR/PairedGain.lean) 证明了给定 `Representation` 时的全频严格改进。`nine` 与 `ten` 的上确界分别小于 $1.278338$ 与 $1.265305$。`window_gain` 取两个正余量的最小值。起点需要无先验红外界的表示。固定参数后 $\mu$ 与频率无关，表示中的轨道行可随频率变化。附录 H 对共同核的求导另需空间论证。四个字段仍待由实际格点估计逐项证明。

### 积分与空间约束

[FourierWindow](PercolationIR/FourierWindow.lean) 的 `cubic_iff` 证明，在非负起点的亚临界参数窗内，对每个有向邻点成立的三次余弦积分上界等价于所有有限移位三角和上界。频域取 $(-1/2,1/2]^d$，角频率为 $2\pi u$。`nine_cubic` 和 `ten_cubic` 分别只要求这个统一界，给出 $1.428313$ 与 $1.326184$ 两个临界三角上界和三个指数。

同一模块 `nine`、`ten` 使用 `Bounds`。其中 `initial` 是真实空间起点，`gain` 是频率和空间估计的同时改进，`integrals` 是二次和三次积分上界。连续性经 [WeightedExit](PercolationIR/WeightedExit.lean)、[SpatialContinuity](PercolationIR/SpatialContinuity.lean) 从格点模型推出。[FourierDiagram](PercolationIR/FourierDiagram.lean) 已证明所用反演。这个分支给出更紧的 $1.39525$ 与 $1.30364$。两种接口都保留全窗口分析条件。

[Walk78](PercolationIR/Walk78.lean) 独立给出七、八维回返和及起点下界。附录 C 的改进起点及全频比较属于纸笔推导和独立有理数计算，本次 Lean 审计只包含其中的游走区间及部分 Fourier 引理。

## 复核

已装匹配版本且有 mathlib 缓存时，在 `lean` 目录运行

```sh
lake build PercolationIR
python3 -B audit.py
```

新机器先按 `lean-toolchain` 安装 Lean，并在 `lean` 下执行 `lake exe cache get`。审计脚本汇总源码摘要、构建模块、生成 `Audit.lean`，逐条检查公开定理依赖的公理，允许 `propext`、`Classical.choice`、`Quot.sound`。本次审计含 1335 条公开定理，输出见[检查记录](../outputs/lean-audit-2026-12-17-rows.log)。新增 `PositiveResidual` 将空间比较转成全频起点界，`CutContraction` 证明给定正核行和控制时切链余项趋零。这两个模块仍需要应用层提供解析估计；它们不形式化附录 D--H 的全部概率和频率计算。

| 源文件 | 经过 Lean 检查的部分 | 应用时还需要的输入 |
|---|---|---|
| [PairedGain](PercolationIR/PairedGain.lean) | 正负组求和、零频修正、低高频余量及全频严格上界 | 格点配对表示、逐项相位和矩估计 |
| [PairedWindow](PercolationIR/PairedWindow.lean) | 从配对表示与其他输入得到第 7 节两维结论 | 以上四项 `Inputs` |
| [PositiveResidual](PercolationIR/PositiveResidual.lean) | 从空间比较和残差非负性导出格点起点的全频估计 | 近点与远点的概率比较、邻点上下界和数值输入 |
| [CutContraction](PercolationIR/CutContraction.lean) | 从 `Control` 推出幂范数界、可求和性、普通和方向余项消失 | 格点路径支配、出口限制、接触矩和一阶行和 |
| [Endpoint](PercolationIR/Endpoint.lean) | 连续性延拓、倒数均值定理、排除临界点超过窗口、易感性夹逼和对数极限 | 亚临界的导数条件、临界发散 |
| [Russo](PercolationIR/Russo.lean) | 给定损失上界和探索等式，推导导数界并闭合窗口 | 概率意义下的探索等式、损失与三角量的比较、局部改进 |
| [Cavity](PercolationIR/Cavity.lean) | 删根上界中的正负号和区间代入，九、十维起点下界 | 删点不等式、随机游走 Green 区间 |
| [Phase](PercolationIR/Phase.lean) | 条件方差的代数上界、奇偶出口比较、整个实区间的斜率检验 | 对称轨道的方差公式、协方差界、实际出口限制 |
| [Certificates](PercolationIR/Certificates.lean) | 两组连续频段的精确余量、由标量关系推出红外界、条件终点 `nine` 和 `ten` | 表中矩数据由实际展开支配，`WindowInput` 与 `CavityInput` 成立 |
| [Renewal](PercolationIR/Renewal.lean) | 线性算子交替展开、两支错阶余项的减号和收敛 | 首合格枢轴等式、绝对质量界 |
| [Triangle](PercolationIR/Triangle.lean) | 在可交换群上从移位有限和上界转到临界普通三角和可和 | 逐点左极限、非负性、单步下界、移位三角估计 |
| [MeanField](PercolationIR/MeanField.lean) | 从双边比较得 β=1、体积尾对数指数 −1/2 (=−1/δ) 和临界无穷簇概率为零 | 从尾界得到磁场定义下的 δ=2，另见 `TailSqrt` 和 `WindowMeanField` |
| [Consequences](PercolationIR/Consequences.lean) | `mean_field_of_triangle` 与 `mean_field_of_shifted` 同时推出三指数与几乎处处所有簇有限 | `TriangleEstimates` 显式接收已发表概率定理的结论；`CriticalClusterLaw` 显式接收簇与观测量的模型关系和不变性 |
| [PublishedTriangleBridge](PercolationIR/PublishedTriangleBridge.lean) | `nine_end_to_end`、`ten_end_to_end` 组合真实 `WindowInput` + `CavityInput`、移位三角输入、`TriangleEstimates`、`CriticalClusterLaw`，得 `GammaOne`、β=1、体积尾指数 −1/2、无临界无穷簇、几乎处处有限及通常磁场指数 δ=2 | 三角路线的模型概率输入，以及根簇磁化 `M(h) ≍ √h` 的双边估计，都是显式假设；尚未证明这些假设对最近邻 Bernoulli 模型成立 |
| [Paired](PercolationIR/Paired.lean) | 正负组一阶矩的区间代入、表 5 六个分量的不等式、单调性及全部迭代上界 | 基础质量和二阶矩必须由同一批实际核控制，卷积需要满足递推上界 |
| [TailLaplace](PercolationIR/TailLaplace.lean) | 有限几何恒等式、双级非负和可和、离散严格尾的层蛋糕恒等式；条件性地由尾 Laplace 变换的平方根双边界推出 `MagneticDeltaTwo` | 非负可和质量及几何尾变换的平方根双边界是显式输入；若解释为完整根簇磁化，还需有限簇概率为 1（排除无穷簇原子），模型尾比较仍未证明 |
| [ClusterLaplace](PercolationIR/ClusterLaplace.lean) | 从根簇取值的期望推出离散尾和恒等式，允许无穷簇原子 | 可测尾事件和 `CriticalClusterLaw` |
| [TailSqrt](PercolationIR/TailSqrt.lean) | 从单调的临界尾双边界推出磁化量的平方根比较及对数斜率 | 体积尾比较及尾和恒等式 |
| [WindowMeanField](PercolationIR/WindowMeanField.lean) | 在闭约束集上用同一个移位和处理删簇损失及左极限，得到粗三角界和三指数 | `DiagramWindow`、起点、已发表比较及模型对应 |
| [FirstEdge](PercolationIR/FirstEdge.lean) | 消去泡图，代入有理上界并取临界极限 | 两条卷积不等式可由 `FirstEdgeKernel` 导出 |
| [FirstEdgeFinite](PercolationIR/FirstEdgeFinite.lean) | 对任意有限简单图，从 Bernoulli 乘积权重证明归一化、删边独立性、首边分解、删星版本及非负加权并界 | 有限顶点集与 $0\le p\le1$ |
| [FirstEdgeLimit](PercolationIR/FirstEdgeLimit.lean) | 将有限图首边界传给潜在的无限格点核 | `BoxApproximation` 需要根邻步对应和各两点函数的极限 |
| [FirstEdgeKernel](PercolationIR/FirstEdgeKernel.lean) | 对任意有限求和集合证明两条卷积估计，消元后取极限，并给出含精细常数的两个应用定理 | `PrefixWindow`、`CavityInput`、`TriangleEstimates`、`CriticalClusterLaw` 及尾事件可测性 |
| [BoxExhaustion](PercolationIR/BoxExhaustion.lean) | 无限乘积法则、有限盒限制、邻点双射和两点函数耗尽收敛。构造 $\mathbb Z^d$ 及 $2d$ 个邻步 | `lattice_firstEdgeKernel` 还需前缀的两个数值界 |
| [KernelLimit](PercolationIR/KernelLimit.lean) | 均匀阈值耦合、参数单调性、有限图连续性、任意 $0<p\le1$ 的全格左极限与邻点概率下界 | `leftLimit` 和 `neighbour_lower` 已实例化 |
| [BernoulliCluster](PercolationIR/BernoulliCluster.lean) | 全格簇、体积尾、无穷簇事件的可测性、平移不变性 | 已提供 `criticalClusterLaw_real` 和 `measurable_tail` |
| [StarGraph](PercolationIR/StarGraph.lean) | 按删去根星后与目标连通的邻点集合分组，证明有限简单图改进的首边界 | 无条件概率分母，含 $p=0,1$ |
| [StarBound](PercolationIR/StarBound.lean) | 任意邻点数的标量不等式、系数单调性、有限卷积与改进上界 | 通用定理接收 `StarInput` |
| [StarLimit](PercolationIR/StarLimit.lean) | 有限图不等式传到无限格点。`lattice_star` 适用于所有维数和概率参数 | 已提供 `StarInput` |
| [WindowComparison](PercolationIR/WindowComparison.lean) | 从窗口夹逼得易感性比较 | 格点应用通过下列熵与二阶矩定理完成其余推导 |
| [LatticeApplication](PercolationIR/LatticeApplication.lean) | 同一概率空间中定义 $p_c$ 和易感性，建立期望等式、临界发散和两维应用 | 下列解析前提尚待形式化 |
| [TiltTransfer](PercolationIR/TiltTransfer.lean) | 有限图簇似然比、单边独立性、换测度和全格极限 | $0<p<p_c$，$0<q<1$ |
| [TiltConsequences](PercolationIR/TiltConsequences.lean) | 从易感性比较推出临界尾和密度比较 | $0<p_c\le 1/2$ 和易感性双边界，均由窗口提供 |
| [ShiftWindow](PercolationIR/ShiftWindow.lean) | `nine_full`、`ten_full` 推出全部指数与较松的三角上界 | 仅需指定全亚临界窗口的移位三角和界 |
| [WalkAvoid](PercolationIR/WalkAvoid.lean) | 删星迭代、非回溯前缀、旁路上界及递推 | Fourier 积分的数值尾估计待接入 |
| [KernelFourier](PercolationIR/KernelFourier.lean) 与 [FourierContinuity](PercolationIR/FourierContinuity.lean) | 正定性、Fourier 非负、亚临界的 $\ell^1$ 连续性、频率上确界连续 | 自举改进待证明 |
| [VolumeOrder](PercolationIR/VolumeOrder.lean) | 附录 A 有限交换群上的体积排序，常数 3 | 非负体积核和质量归一化 |
| [MarkedTriangle](PercolationIR/MarkedTriangle.lean) | 附录 A 的离散求和，常数 16 | 体积尾、标记分支上界和实际核对应 |

## 第 2 节的删簇导数

[完整说明](../proofs/deletion-formalization-2026-12-17.md)列明有限图公式、全格极限、事件可测性和全部量词。主要入口是 [InfiniteRusso](PercolationIR/InfiniteRusso.lean) 的 `identity`、`deletion` 和 [LatticeApplication](PercolationIR/LatticeApplication.lean) 的 `window_deletion`。

- `identity` 只需 $0<p<q<1$ 和 $q$ 处两点函数可和。它包括实际易感性的可微性、闭枢轴与两份独立配置的删簇公式。
- `deletion` 再用 $d>0$ 和 $p\le 1/2$，给出在最近邻方向上取最大值的三角损失界。有限 BK、全格 BK 及分支路径均已在 Lean 中证明。
- `window_deletion` 在 $p$ 和临界点之间选择 $q$，由 `Sharpness.finite` 给出所需可和性。`AnalyticWindow` 现在有五个字段。

## 第 3 节的起点

[完整推导与输入](../proofs/seed-formalization-2026-12-17.md)列出 15 个删根模块和首批 6 个随机游走模块。`SeedInverse.reciprocal` 已对实际两点函数证明倒数不等式，`SeedHarmonic.cavity` 以缺度最大值原理处理删点和删边，`WalkReturn.green` 从回返和构造全部 Green 函数输入。

[WalkCertified](PercolationIR/WalkCertified.lean) 以九维 142 步和十维 84 步前缀及逐项可检验的多项式尾界证明两组无穷回返和区间。参见[数值构造与核查](../proofs/walk-certified-2026-12-17.md)。

## 第 7 节的格点入口

2026 年 12 月 17 日的[完整审计](../outputs/lean-audit-2026-12-17-rows.log)记录了 3332 个构建作业与 1335 条公开定理。`Audit.lean` 列出逐条 `#print axioms` 检查。通过审计只说明所列声明的公理依赖均在允许范围内，定理中列出的前提仍需成立。

| 维数 | 方向数 | $p_I$ | $B$ 输入 | $U_p$ 输入 | $p_c$ 上界 | 普通首边界 | 删星后上界 |
|---|---|---|---|---|---|---|---|
| 9 | 18 | $1/17$ | .02838761 | .365189 | .0599852 | 1.4191 | 1.39525 |
| 10 | 20 | $1/19$ | .02092135 | .283037 | .053325 | 1.31983 | 1.30364 |

[锐性与起点可和性](../proofs/sharpness-2026-12-17.md)现已全部证明。`LatticeSharp.iff_subcritical` 和 `StartStrict.summable` 给出亚临界可和性及两维起点的严格次临界性。`nine_seed` 与 `ten_seed` 是两个无条件的起点下界。`start`、`continuous`、`improve` 要求一组连续约束在起点成立并在整个亚临界窗口严格改进。`pair`、`shifted` 是约束下任意有限求和域的两条前缀界。`window_deletion` 已用 `sharp.finite` 独立推出删簇导数等式和损失界。首合格枢轴的逐阶支配、带位移矩界、游走积分和空间改进属于剩余的窗口估计，尚未整套形式化。`WalkCertified.nine` 和 `WalkCertified.ten` 无条件给出 `ReturnBounds`。两维的 `CavityInput` 也已无条件证明。

`expectedVolume` 在扩展非负实数中用逐点指标求和再积分。`susceptibility_eq` 证明了它与两点和实投影的关系。Lean 对发散实级数的 `tsum` 取值为零，故临界发散通过 `¬ Summable` 表达。`divergence` 从上面的 `sharp`、有限子和与左连续性证明亚临界易感性趋于正无穷。`nine_triangle` 和 `ten_triangle` 不需要任何磁化假设。

## 读早期接口时的区别

`nine_end_to_end` 和 `ten_end_to_end` 保留独立的 `MagneticSquareRootInput`。较新的 `nine_mean_field_from_window`、`ten_mean_field_from_window` 及上面两个 `from_prefix` 定理均从临界尾和可测性导出磁化的平方根比较。`MeanFieldConclusion.delta` 是体积尾的对数斜率 $-1/2$。通常磁场指数由 `MagneticDeltaTwo` 表示，结论是 $\delta=2$。旧 `TailLaplace` 只处理有限体积质量，`ClusterLaplace` 已覆盖无穷体积原子。

### 路径选择、删点与卷积比较

[FirstPathHarris](PercolationIR/FirstPathHarris.lean) 对可数乘积空间中按次序选取的开路径证明了未用边事件的条件 Harris 比较。[UniqueEntrance](PercolationIR/UniqueEntrance.lean) 在有限简单图上证明唯一成功首边的计数和删去两个邻点的损失。[TwoNeighbourScalar](PercolationIR/TwoNeighbourScalar.lean) 的 `Polygon` 各行以三条概率不等式以及绕行、路径长度的上界为前提。真实格点的多边形计数和各项极限仍由纸笔推导给出。

[PrefixPower](PercolationIR/PrefixPower.lean) 对亚临界格点连接核证明正前缀支配下的二、三次卷积比较。`shifted_window` 仍需对邻点和支配核的移位二、三次卷积给出数值上界。`CutContraction` 和 `PairedGain` 分别给出了抽象正核收缩与配对表示下的频率严格改进。实际格点的正核支配和配对表示仍须另证。
