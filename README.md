# A 17-state binary blank-tape machine for Goldbach

[中文说明](README.zh-CN.md) · [Lean theorems](Verification.lean) · [Table](machine.json) · [Simulator](simulate.py) · [Motion observer](observe.py) · [Sources](THIRD_PARTY_NOTICES.md)

**A complete configuration repeats if and only if some even integer at least four cannot be written as the sum of two primes.** A complete configuration consists of the control state, the absolute head position and the entire tape. If a repeat occurs, the eventual period is exactly two. The tape then identifies the least counterexample.

There are 17 working states, one head and one two-way infinite tape. Start in **A** at coordinate **0** with **every cell zero**. All 34 instructions are defined. The machine always runs forever. Only the observer can stop. The result leaves strong Goldbach open and establishes no minimum state count for a Turing machine. The [18-state halting machine][Halt] has the ordinary halting equivalence.

## Verify and run

The [Lake project](lakefile.toml) pins Lean 4.36.0. Its proofs import only local modules and Lean's standard library. The simulator and [tests](test_machine.py) use Python 3.10+ and its standard library. Run at the repository root with [Elan](https://github.com/leanprover/elan) and Python installed.

```sh
lake build
python -B -m unittest -v
python -B simulate.py 14
python -B simulate.py --pair 8 3
python -B observe.py --check
python -B observe.py --pair 8 3
```

The default observer finishes on **entry** to the requested even sum. The 14 example completes all checks through 12. The 100 example takes 13,027,450 individual transitions. To change the observation budget, use `--limit` with `simulate.py`. A timeout makes no claim about future repeats.

| Transitions from the blank start | Pair reached |
|---:|---|
| 58 | 3 + 3 |
| 136 | 5 + 3 |
| 312 | 7 + 3 |
| 674 | 9 + 3 |
| 1,049 | 8 + 4 |
| 1,228 | 7 + 5 |
| 1,686 | 11 + 3 |

**Separate diagnostic.** The option `--pair 8 3` deliberately preloads the odd sum 11. It reaches $B(1,10)$ at step 941 and the M signal at step 942. Step 943 repeats step 941. The direction observer first alarms at step 945. This illustrates the cycle on a finite test. Even preloaded even sums may be misleading. Starting at $B(3,9)$ skips the solution $7+5$ of 12. The theorem uses only the blank start.

## Table and cycle

The row order is `ABCDFGHIJKLMNOPQR`. Retaining the original labels leaves a gap at E. Each row gives the read-0 instruction followed by the read-1 instruction. For example, `0LM` writes 0, moves left and enters M.

```text
1RK1RA_0LM0RB_1LB0RC_1RO1LO_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RR_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LQ1RM_0LJ1LP_0LP1LQ_1LP1RC
```

The [18-state reference proof](GoldbachBlank.lean) uses the same search. It has two states E and M that both execute `0LG` on 0. Redirect B0 from `0LE` to `0LM` and delete E. Every defined reference step is preserved by this relabeling. At an E1 stop, M now scans a 1 with a 0 immediately to its right. M1 executes `1RB` and B0 executes `0LM`. Both preserve the tape and the complete configuration returns after two moves.

The blank run reaches $B(3,3)$ after 58 steps. A pair $B(p,q)$ has the word $11\,0^p1^q$ surrounded by zeros, with B reading the last zero of the gap. Arithmetic is implicit in the table. The left addend is tested first by descending trial division. An even sum $n\ge 6$ starts at $B(n-3,3)$. The proof handles $4=2+2$ directly.

| Condition | Result |
|---|---|
| Composite $p$ | $B(p-1,q+1)$ |
| Prime $p$, composite $q$ | $B(p-2,q+2)$ |
| Both prime | $B(p+q-1,3)$, beginning the next even sum |
| $p=1$ | The two-cycle begins |

For the first three rows, $p,q\ge3$. In the second row the skipped split has two even terms on a real even stage, with right term greater than 2. A failed stage exhausts its candidates in finitely many steps. If every stage succeeds, the distance from the head to the left marker at stage entry grows without bound. Any repeat in a deterministic run would restrict the run to finitely many configurations, which rules out such growth.

At an M signal, the ones are exactly at offsets $-1,0$ and $2,3,\ldots,N$ from the head. The length of the right block plus one gives the least counterexample $N$. If the reference stops at step $s$, the first M signal occurs at $s$ and the first repeated configuration at $s+1$. For $p>0$, times $a$ and $a+p$ agree exactly when $p$ is even and a reference stop occurs by time $a+1$.

## Where to check the proof

The public results live in `GoldbachBounce.Blank.Loop`. The definition [`IsPrime`](GoldbachBlank.lean#L45) requires $n\ge 2$ and forbids any divisor $d$ with $2\le d<n$. The two prime addends may be equal.

| Module | Results |
|---|---|
| [Verification](Verification.lean) | `explicit_repeat` quantifies over two distinct times. `goldbach_iff_no_repeat` gives the positive formulation. `two_step_iff`, `every_signal`, `boot17` and `all_used` cover two-step recurrence, output, startup and use of all 34 entries in the first 1,025 moves. |
| [Machine](GoldbachBlankLoop.lean) | `state_count`, `rule`, `seed`, `simulation`, `counterexample_iff`. Each step is total on any tape. |
| [First repeat](GoldbachBlankFirst.lean) | `whenRepeat`, `earliest`, `firstSignal`, `reports_iff` and `sameRepeat`. Equality relative to the head adds no repeats on the blank run. |
| [Numbered table](GoldbachLoopRelative.lean) | The head-relative machine uses `Fin 17` and starts in 0. `Relative.cells` compares all entries. `relative_run` proves agreement after any number of steps. `Relative.counterexample_iff` states the result directly for this model. |
| [Motion](GoldbachBlankMotion.lean) and [observer](GoldbachBlankObserver.lean) | `Motion.four_iff` and `Motion.trips` prove the local criterion and the observer delay. |
| [Three-state check](GoldbachBlankMinimal.lean) and [optimality](GoldbachBlankAlarm.lean) | `Motion.sharp`, `Motion.minimum` and `Motion.actualAlarm` formalize the observer claims below. |

Lake prints axiom dependencies. The absolute and numbered relative equivalences use only `propext` and `Quot.sound`. Some observer proofs additionally use `Classical.choice`. Python checks the two Lean tables, the reference merge, JSON and both documents. It independently replays the relative machine for 10,000 blank steps, tests 324 pairs against trial division and checks the observer.

## Optional direction-only observer

On any configuration of this table, the next four directions alternate (`LRLR` or `RLRL`) exactly when the configuration returns in two steps. To recognize failure from the blank start it suffices to look for `LRLR`. The observer receives one direction after each step and never controls the machine. Starting in memory 0, it first rings at $s+3$ if the reference stops at $s$.

| Memory | L | R |
|---:|---:|---:|
| 0 | 1 | 0 |
| 1 | 1 | 2 |
| 2 | 3 | 0 |
| 3 | 1 | 2 and ring |

The minimum of four memory states has a precise hypothesis. A deterministic observer must remain silent on the first 122 actual moves and still be able to ring on *some* continuation, even a hypothetical one. Checking all $3^6$ transition tables and three initial memories shows that three states cannot meet this condition. A three-state witness can stay quiet for 121 moves and ring at 122. This bound concerns observer memory only.

## Related work

This blank-start table differs from both the [earlier 18-state cycle machine][Cycle] and its [17-state derivative with a mark at −7][Marked]. It derives from the [18-state blank-tape halting table][Halt]. See the [source and license notes](THIRD_PARTY_NOTICES.md) for earlier work and attribution.

[Halt]: https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798
[Marked]: https://github.com/skayla2007/goldbach-18-blank-cycle/blob/3ac5f34cd59f1481446a34513178e3f90f324b50/seventeen.md
[Cycle]: https://github.com/skayla2007/goldbach-18-blank-cycle/tree/3ac5f34cd59f1481446a34513178e3f90f324b50
