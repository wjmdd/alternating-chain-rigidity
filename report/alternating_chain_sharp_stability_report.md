# 交替指数粒子链的周期族刚性与锐局部谱

## 与原仓库结果的边界

原仓库公开结果主要处理高斯势的四粒子反例、一般偶数粒子的高斯能量表示以及相关 Fourier 能量。这里新增的对象是交替指数递推
`(1 + q_i)t_i = 1 - q_i`、`p_i + q_i p_{i+a} = 1 - q_i`，目标是证明能量超额对 gap-factor 离散变差的定量控制。因而本报告的周期族刚性定理不等同于原仓库已有的高斯能量形式化，也不对整个研究方向作首创权声明。

这次结果已经从四点公式提升到任意有限周期。关键对象仍是

\[
(1+q_i)t_i=1-q_i,\qquad
p_i+q_i p_{i+1}=1-q_i,
\]

其中下标按周期平移。Lean 中不再把周期硬编码成四个坐标，而是使用任意有限加法群 `G` 和一个步长 `a`。取 `G = ZMod n`、`a = 1` 就得到每个正周期 `n` 的版本。

`finite_cycle_identity` 证明了周期无关的精确恒等式

\[
4\sum_i(t_i-p_i)=
\sum_i t_i\bigl(p_i-p_{i+a}\bigr)^2.
\]

证明只使用递推关系和有限和在平移下不变。令

\[
r_i=t_i-p_{i+a},
\]

则同一个恒等式可以精确改写成

\[
4\sum_i(t_i-p_i)=\sum_i(1-q_i^2)r_i^2,
\]

而 gap-factor 的变化满足

\[
4\sum_i(q_i-q_{i+a})^2
=\sum_i\Bigl((1+q_i)(1+q_{i+a})
(r_i+q_{i+a}r_{i+a})\Bigr)^2.
\]

四点文件中的 `four_cycle_exact_quadratic_forms` 是这两个公式的显式特例。周期族文件直接对任意有限群证明它们所需的平移和恒等式。

第二个结构性结果是 `finite_cycle_response_operator_bound`

\[
\sum_i(r_i+q_{i+a}r_{i+a})^2
\leq (1+\rho)^2\sum_i r_i^2,
\qquad 0\leq q_i\leq\rho.
\]

证明把每一项展开成平方和，使用

\[
2q_{i+a}r_ir_{i+a}
\leq \rho(r_i^2+r_{i+a}^2),
\qquad q_{i+a}^2\leq\rho^2,
\]

再利用平移重排。它保留了循环算子的真实范数 `(1+ρ)^2`，所以去掉了第一版证明中的因子 `2(1+ρ²)`。

由这两个精确结构，`finite_cycle_quantitative_rigidity_improved` 给出任意有限周期的全局定理

\[
\boxed{
(1-\rho)\sum_i(q_i-q_{i+a})^2
\leq
(1+\rho)^5\sum_i(t_i-p_i)
}.
\]

`zmod_cycle_quantitative_rigidity_improved` 把它写成 `ZMod n` 上的周期定理。它覆盖所有正周期，因此四点、六点、八点和十点都只是同一个 Lean 定理的实例。对应的能量下界是

\[
\sum_i(t_i-p_i)
\geq \frac{1-\rho}{(1+\rho)^5}
\sum_i(q_i-q_{i+1})^2.
\]

这个常数的结构意义已经可以确定。对均匀构型做线性化并用循环 Fourier 模分解，周期 `n` 的第一个非平凡模给出候选局部锐系数

\[
c_n^*(\rho)=
\frac{1-\rho}
{(1+\rho)^3\bigl(1+2\rho\cos(2\pi/n)+\rho^2\bigr)}.
\]

当 `n=4` 时，这变成

\[
c_4^*(\rho)=
\frac{1-\rho}{(1+\rho)^3(1+\rho^2)},
\]

`four_cycle_uniform_response_sharp` 和 `four_cycle_uniform_mode_attains_sharp` 已经在 Lean 中证明了它的局部谱界和非零等号模 `x=(a,b,-a,-b)`。当 `n=6` 时，系数变成

\[
c_6^*(\rho)=
\frac{1-\rho}{(1+\rho)^3(1+\rho+\rho^2)},
\]

`six_cycle_uniform_response_sharp` 用显式平方和证明了它，`six_cycle_uniform_mode_attains_sharp` 给出等号见证 `x=(2,1,-1,-2,-1,1)`。六点平方和的零均分解为

\[
\begin{aligned}
\sum_i x_i^2-2\sum_i x_ix_{i+1}
&=\frac16(2x_0-x_1-x_2+2x_3-x_4-x_5)^2\\
&\quad+\frac12(x_1-x_2+x_4-x_5)^2\\
&\quad+\frac12(x_0-x_1+x_2-x_3+x_4-x_5)^2.
\end{aligned}
\]

令 `n` 趋于无穷时，`cos(2π/n)` 趋于 1，于是

\[
\lim_{n\to\infty}c_n^*(\rho)
=\frac{1-\rho}{(1+\rho)^5}.
\]

这说明已经形式化的全局系数正好是无限周期 Fourier 常数的极限。有限周期的 `c_n^*` 还要比这个极限大，四点和六点的 Lean 结果已经展示了这一点。一般 `n` 的 Fourier 对角化以及“变系数全局最坏情形恰在均匀边界”的完整证明仍是后续主问题，当前报告不把它们写成已经完成的 Lean 定理。

独立的 `Fraction` 诊断现在覆盖周期 4、6、8、10。每个周期抽取 1125 组有理数样本，总计 4500 组。每组都精确检查了原始能量恒等式、`r` 二次型恒等式和改进后的全局系数，结果为 0 违例。六点谱界另外做了 2000 组精确零和样本。脚本输出的最小改进界余量约为 `9.23×10⁻⁵`。这些检查支持 Fourier 锐常数的研究方向，但不替代一般周期的 Fourier 形式化。

目前的形式化文件如下。

- [PeriodicCycleCore.lean](../lean/PeriodicCycleCore.lean) 证明任意有限周期的平移求和、精确恒等式和响应算子界。
- [PeriodicGlobalStability.lean](../lean/PeriodicGlobalStability.lean) 证明任意有限周期的全局改进刚性定理，并给出 `ZMod n` 包装定理。
- [ImprovedGlobalStability.lean](../lean/ImprovedGlobalStability.lean) 保留四点版本，便于直接和旧的四点文件对照。
- [SharpLocalStability.lean](../lean/SharpLocalStability.lean) 证明四点锐局部谱界和精确二次型。
- [SharpPeriodSix.lean](../lean/SharpPeriodSix.lean) 证明六点锐局部谱界及等号模。
- [NewQuantitativeStability.lean](../lean/NewQuantitativeStability.lean) 提供旧四点恒等式，四点精确二次型文件会导入它。
- [verify_sharp_candidate.py](../verification/verify_sharp_candidate.py) 使用 `Fraction` 做周期 4、6、8、10 的独立精确检查。

在 `lean/` 目录执行 `lake build PeriodicGlobalStability ImprovedGlobalStability SharpLocalStability SharpPeriodSix` 已通过。对新增主定理执行 `#print axioms`，Lean 给出的依赖只有 `[propext, Classical.choice, Quot.sound]`。
