# 17 态二符号空带图灵机与哥德巴赫猜想

[English](README.md) · [Lean 主定理](Verification.lean) · [转移表](machine.json) · [模拟器](simulate.py) · [方向观察器](observe.py) · [来源与许可](THIRD_PARTY_NOTICES.md)

**从全零纸带出发，出现重复的完整配置，当且仅当存在一个不小于 4 的偶数，不能写成两个素数之和。** 完整配置包括控制状态、读头的绝对坐标和整张纸带。若出现重复，最终周期恰好为 2，纸带上还能读出最小反例。

机器有 17 个工作态、一个读头和一条双向无限纸带。初态为 **A**，读头在坐标 **0**，纸带上**每格都是 0**。全部 34 条指令都有定义，机器始终运行。观察器可以在检测到重复时结束观察。具有普通停机等价的是[另一张 18 态表][Halt]。本结果没有判定强哥德巴赫猜想的真假，也没有证明图灵机状态数最小。

## 复核与运行

[Lake 项目](lakefile.toml)使用 Lean 4.36.0，证明只依赖本仓库模块和 Lean 标准库。模拟器与[测试](test_machine.py)只需要 Python 3.10 或更高版本的标准库。安装 [Elan](https://github.com/leanprover/elan) 与 Python 后，在仓库根目录运行以下命令。

```sh
lake build
python -B -m unittest -v
python -B simulate.py 14
python -B simulate.py --pair 8 3
python -B observe.py --check
python -B observe.py --pair 8 3
```

模拟器默认在**进入**指定偶数对应的轮次时结束观察。例如参数 14 表示已完成到 12 的检查。参数 100 需执行 13,027,450 次转移。`simulate.py` 的 `--limit` 可指定观察步数上限。达到上限无法断定以后是否会重复。

| 从空带起执行的步数 | 到达数对 |
|---:|---|
| 58 | 3 + 3 |
| 136 | 5 + 3 |
| 312 | 7 + 3 |
| 674 | 9 + 3 |
| 1,049 | 8 + 4 |
| 1,228 | 7 + 5 |
| 1,686 | 11 + 3 |

**单独诊断。** `--pair 8 3` 人为载入奇数和 11。第 941 步到达 $B(1,10)$，第 942 步出现 M 信号，第 943 步重复第 941 步的完整配置，第 945 步方向观察器首次报警。这样可以在有限时间里观察二周期。人为载入偶数分拆也可能误导，例如从 $B(3,9)$ 开始会跳过 $7+5=12$。主定理只针对全零带启动。

## 转移表与循环原理

行的顺序为 `ABCDFGHIJKLMNOPQR`，沿用原表的字母，去掉 E。每行先读 0，后读 1。例如 `0LM` 表示写 0、向左一格、进入 M。

```text
1RK1RA_0LM0RB_1LB0RC_1RO1LO_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RR_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LQ1RM_0LJ1LP_0LP1LQ_1LP1RC
```

[18 态参考机](GoldbachBlank.lean)的 E 和 M 读 0 时都执行 `0LG`。把 B0 从 `0LE` 改成 `0LM`，删去 E。参考机每一条已定义的转移在合并后仍然保持。参考机若停在 E1，17 态机此时处于 M，头下为 1，右邻为 0。M1 执行 `1RB`，B0 执行 `0LM`。这两步都不改变纸带，两步后回到同一完整配置。

空带运行 58 步到达 $B(3,3)$。记 $B(p,q)$ 为纸带上出现 $11\,0^p1^q$，外围全零，状态 B，读头在间隔的最后一个 0 上。机器按表执行倒序试除，先判断左数。偶数 $n\ge6$ 从 $B(n-3,3)$ 开始搜索。证明单独处理 $4=2+2$。

| 条件 | 结果 |
|---|---|
| 左数为合数 | $B(p-1,q+1)$ |
| 左数为素数、右数为合数 | $B(p-2,q+2)$ |
| 两数均为素数 | $B(p+q-1,3)$，进入下一个偶数 |
| $p=1$ | 进入二周期 |

前三行要求 $p,q\ge3$。第二行在真实的偶数轮次中跳过的分拆由两个偶数组成，且右数大于 2。失败的轮次会在有限步内穷尽候选。若所有轮次都成功，每轮入口处读头到左标记的距离会无限增长。确定性运行一旦重复，此后只能遍历有限多个配置，无法容纳这样的增长。

在 M 信号处，所有 1 相对于读头的坐标恰为 $-1,0$ 和 $2,3,\ldots,N$。右侧连续 1 的个数加一就是最小反例 $N$。若参考机在第 $s$ 步停机，第一次 M 信号在第 $s$ 步，第一次看到曾出现过的配置在第 $s+1$ 步。对于 $p>0$，时刻 $a$ 与 $a+p$ 配置相同，当且仅当 $p$ 为偶数且参考机至迟在时刻 $a+1$ 已停机。

## 查阅证明

主要结果位于命名空间 `GoldbachBounce.Blank.Loop`。[`IsPrime`](GoldbachBlank.lean#L45) 要求 $n\ge2$ 且没有满足 $2\le d<n$ 的因数 $d$。两个素数可以相等。

| 模块 | 结论 |
|---|---|
| [主定理](Verification.lean) | `explicit_repeat` 直接量化两个不同时刻。`goldbach_iff_no_repeat` 给出哥猜与永不重复的等价。`two_step_iff`、`every_signal`、`boot17`、`all_used` 分别验证二周期、信号读数、启动和前 1,025 步已用遍 34 条指令。 |
| [17 态机](GoldbachBlankLoop.lean) | `state_count`、`rule`、`seed`、`simulation` 和 `counterexample_iff`。任意纸带上的每一步都有定义。 |
| [首次重复](GoldbachBlankFirst.lean) | `whenRepeat`、`earliest`、`firstSignal`、`reports_iff` 和 `sameRepeat`。即使以读头为原点比较纸带，也不会在空带运行中引入额外的重复。 |
| [编号转移表](GoldbachLoopRelative.lean) | 相对坐标机使用 `Fin 17`，从 0 号状态开始。`Relative.cells` 逐项校验表，`relative_run` 证明任意步数下的一致性，`Relative.counterexample_iff` 直接给出该模型的等价定理。 |
| [移动方向](GoldbachBlankMotion.lean) 与 [观察器](GoldbachBlankObserver.lean) | `Motion.four_iff` 和 `Motion.trips` 证明局部判据与报警延迟。 |
| [三态检验](GoldbachBlankMinimal.lean) 与 [最优性](GoldbachBlankAlarm.lean) | `Motion.sharp`、`Motion.minimum` 和 `Motion.actualAlarm` 证明下面的观察器结论。 |

Lake 会打印公理依赖。绝对坐标与编号相对坐标下的重复等价均只依赖 `propext` 和 `Quot.sound`。部分观察器证明还使用 `Classical.choice`。Python 测试比对两种 Lean 表、参考机合并、JSON 与两份说明，独立复算相对坐标机空带前 10,000 步，用试除检查 324 组数对并核对方向观察器。

## 可选的方向观察器

对这张表的任意配置，接下来四次移动左右交替（`LRLR` 或 `RLRL`），当且仅当两步后回到同一配置。要从空带运行中识别失败，只检测 `LRLR` 就够了。观察器每步仅读取移动方向，不能控制机器。它从记忆状态 0 开始，若参考机在第 $s$ 步停机，则在第 $s+3$ 步首次报警。

| 当前记忆 | 读 L | 读 R |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 1 | 2 |
| 2 | 3 | 0 |
| 3 | 1 | 2 并报警 |

四态最少有具体前提。确定性观察器在真实启动的前 122 步必须保持安静，并且存在某种后续方向串能使它报警，哪怕这个方向串只是假设的。检查全部 $3^6$ 张三态转移表及每张表的三个起始状态可知，三态无法满足这一条件。另有一张三态见证表能在前 121 步保持安静，第 122 步恰好报警。这里的下界只涉及外部观察器的记忆状态数。

## 相关工作

本仓库的全零启动机器由 [18 态空带停机表][Halt]合并而来，区别于[早期 18 态空带循环机][Cycle]及其[在 −7 处需要一个标记的 17 态衍生机][Marked]。详见[来源与许可说明](THIRD_PARTY_NOTICES.md)。

[Halt]: https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798
[Marked]: https://github.com/skayla2007/goldbach-18-blank-cycle/blob/3ac5f34cd59f1481446a34513178e3f90f324b50/seventeen.md
[Cycle]: https://github.com/skayla2007/goldbach-18-blank-cycle/tree/3ac5f34cd59f1481446a34513178e3f90f324b50
