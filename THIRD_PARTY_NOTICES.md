# Sources and acknowledgments

This repository was prepared from skayla2007's TuringMachine research with assistance from OpenAI Codex. It studies a new 17-state table obtained by merging E and M in the [18-state blank-tape halting machine][Halt]. The working-state names deliberately skip E.

- [GoldbachBlank.lean](GoldbachBlank.lean) is the [reference proof](https://github.com/skayla2007/goldbach-18-blank-halt/blob/c5627fe6946be89b01ee2d66e1cf713eb698d798/GoldbachBlank.lean) from skayla2007's 18-state halting repository. The [numbered model](GoldbachLoopRelative.lean), simulator and tests adapt the corresponding [relative presentation](https://github.com/skayla2007/goldbach-18-blank-halt/blob/c5627fe6946be89b01ee2d66e1cf713eb698d798/GoldbachBlankRelative.lean), replay and checks to the total 17-state table. This build uses only Lean's standard library and local modules.
- Common list and arithmetic definitions, finite-to-infinite tape lemmas and parts of the trial division proof trace back to [GoldbachBounce.lean](https://github.com/skayla2007/goldbach-18-blank-cycle/blob/3ac5f34cd59f1481446a34513178e3f90f324b50/GoldbachBounce.lean). The namespace `GoldbachBounce` reflects this history. The earlier [18-state cycle repository][Cycle] includes a [17-state version requiring an initial mark][Marked] with different instructions. The [18-state one-mark halting machine][One] is another related project.
- The earlier cycle work discusses the [Cryptids Core12 design][Core], [STARDUSTLC666's F12 pair rules][F12], [pacholigoooo's JQuick table][JQuick] and the [independent 18-state cycle criterion by STARDUSTLC666][Motion]. See [the earlier source notes](https://github.com/skayla2007/goldbach-18-blank-halt/blob/c5627fe6946be89b01ee2d66e1cf713eb698d798/THIRD_PARTY_NOTICES.md). We make no claim of priority or a minimum number of Turing machine states.
- Google DeepMind's [Cryptids Goldbach19.lean][Crypto19] credits Teruhashisama with assistance from Gemini-neon. It traces the machine to the 25-state baseline of Andrew Yao and Yijun Leng and the 21-state machine of Maxence Faldor and Moritz Firsching. Its notice reads “Copyright (c) 2026 Google LLC. All rights reserved.” The upstream work is released under the [Apache License 2.0](licenses/Apache-2.0.txt). The license file reproduces the [upstream license](https://github.com/google-deepmind/cryptids/blob/e525a72eafd243c034206e4a1ac2220f63661518/LICENSE) at that revision. No Cryptids code is imported by the build. No separate blanket license grant is made for new material.

## 中文

本仓库源自 skayla2007 的 TuringMachine 研究，由 OpenAI Codex 辅助构造、证明和复核。17 态空带机由[18 态空带停机表][Halt]的 E、M 合并得到，沿用了原有的 18 态参考证明，并对编号表、模拟器和测试作了适配。通用引理和试除方法可追溯到[早期空带循环机][Cycle]和[单标记停机机][One]。早期的[单标记 17 态机][Marked]拥有不同的转移表和初始条件。

相关研究包括 [Cryptids Core12][Core]、[STARDUSTLC666 的 F12][F12]、[pacholigoooo 的 JQuick][JQuick] 和[STARDUSTLC666 独立提出的 18 态循环判据][Motion]。上述 [Cryptids 的 19 态机][Crypto19]由 Teruhashisama 在 Gemini-neon 协助下完成，沿用了 Andrew Yao、Yijun Leng 的 25 态工作和 Maxence Faldor、Moritz Firsching 的 21 态工作。所附的 [Apache 2.0](licenses/Apache-2.0.txt) 许可证对应上游作品，未对新增内容另作统一授权。

[Halt]: https://github.com/skayla2007/goldbach-18-blank-halt/tree/c5627fe6946be89b01ee2d66e1cf713eb698d798
[Marked]: https://github.com/skayla2007/goldbach-18-blank-cycle/blob/3ac5f34cd59f1481446a34513178e3f90f324b50/seventeen.md
[Cycle]: https://github.com/skayla2007/goldbach-18-blank-cycle/tree/3ac5f34cd59f1481446a34513178e3f90f324b50
[One]: https://github.com/skayla2007/goldbach-18-one-mark/tree/d213786442300445db2086620d0ac983001b5814
[Crypto19]: https://github.com/google-deepmind/cryptids/blob/e525a72eafd243c034206e4a1ac2220f63661518/Cryptids/Goldbach19.lean
[Core]: https://github.com/google-deepmind/cryptids/blob/b4d84c3c5a9561a5b5eaac611262014a367e8446/Cryptids/Core12.lean
[F12]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/f7862897a0b2c1575cf938e3a9a3ff26889b6280/lean/F12PairRules18.lean
[JQuick]: https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20559332
[Motion]: https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a8d425b24e618bda9eb53b696d0a5b8400cfa921/research/r32/motion/README.md
