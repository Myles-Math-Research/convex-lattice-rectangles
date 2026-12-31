# 无孔凸格点集中的矩形

[English](README.md) · [英文论文](manuscript/paper.pdf) · [源稿](manuscript/paper.tex) · [Lean 源码](lean/Rectangles.lean) · [核验范围](VERIFICATION.md)

18 行、18 列的正方形格网确定 45,665 个矩形。论文图 1 的等点数圆盘确定 45,534 个。把圆盘边界稍微向四条对角线方向扩展，同时收进靠近坐标轴的部分，换掉 11 个点后能得到 46,086 个。这些是具体构型的精确计数，324 点的最优值仍未确定。

取标准方格纸上的 $N$ 个点，要求凸包中的所有格点都已取到。按无序四点集计非退化矩形，包含倾斜矩形和正方形。论文给出的最大数为

$$M(N)=\frac{3}{\pi^3}N^2\log N+O(N^2).$$

[前作](https://arxiv.org/pdf/2604.22456v2#page=18)给出了正方形网格的两项公式。本稿允许所有凸形状随点数变化。统一估计覆盖任意细长的凸格点集，并给出相对圆盘的面积差平方损失。矩形数与最大值的比趋于 1，当且仅当凸包缩放到单位面积、适当平移后，与圆盘的对称差面积趋于零。取 $N=k^2$ 时，圆盘与正方形的计数比趋于约 1.07744。

更细的公式中，圆盘达到最大值的前两项。第三项体现了方格方向的影响，最大值比圆盘多一个正的 $N^2/\log N$ 量级。扣除第三项后的误差为 $O(N^2/(\log N)^{6/5})$。论文还给出近最优边界在相应尺度下的均方极限，命题 11 把计数差距换成对全部非共线构型都适用的面积差估计。结论不覆盖任意删点，也没有给出何时开始始终领先的具体门槛。

## 复验

在根目录用 Python 3.11 或更新版本运行，保持断言开启。下列检查只用标准库。

~~~sh
python -B checks/counts.py
python -B checks/counts.py --compare
python -B checks/coefficients.py
python -B checks/chords.py
~~~

第一项核对小例子和图 1 的源码。第二项加算较大的样本及边界变形。后两项用浮点数核对系数并以平行截线独立复算，数学证明见论文。[参考输出](checks/expected)中的浮点尾数可能随平台略有变化。

Lean 4.33.1 核验了每个矩形恰有 16 种带符号表示、任意方向的窄条宽度限制及若干关键引理。一般渐近定理与变分论证仍为纸面证明。具体命令、假设和核验边界见[核验说明](VERIFICATION.md)。可直接阅读成稿，另按[构建说明](manuscript/BUILD.md)取回指定版本的上游样式并复编译。

## 状态与许可

这篇预印本未经同行评议，尚需独立人工审阅。OpenAI Codex 参与了数学推导、文献核查、写作、编程和验证。

引用时请注明英文题名 *The Disk Limit for Rectangles in Convex Lattice Sets*、[版本 1.0.0](https://github.com/Myles-Math-Research/convex-lattice-rectangles/releases/tag/v1.0.0) 和年份 2026。

[检查程序](checks)和 [Lean 源码](lean)中的原创代码采用 [MIT](LICENSE-CODE)。原创论文文字、图、文档和示例输出采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，复用时保留出处、许可链接并说明修改。排版脚本与空白骨架保留[原有 MIT 声明](manuscript/STYLE-LICENSE)。仓库和发布包均不附带官方样式。JMLR 样式、字体、Lean、Mathlib 及其他第三方材料保留各自条款。
