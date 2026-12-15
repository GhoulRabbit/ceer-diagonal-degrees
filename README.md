# Degrees of diagonal functions for computably enumerable equivalence relations

Zirun Nie, Qiuzhen College, Tsinghua University. Version 2.0, 16 December 2026.

[Paper](paper.pdf) · [Source](paper.tex) · [Citation](CITATION.cff)

## Which Turing degrees compute a diagonal for every nontrivial computably enumerable equivalence relation?

A diagonal function sends each input outside its equivalence class. PA degrees form a proper subclass of Diag, which in turn is a proper subclass of the DNR degrees. One Diag degree computes no computably bounded diagonally nonrecursive function. For a single fixed nontrivial equivalence relation almost no oracle computes a diagonal.

Over RCA₀ the diagonal principle lies strictly between DNR and weak König’s lemma and is incomparable with weak weak König’s lemma. In the uniform problem the unmarked task is Weihrauch equivalent to the product of the marked task and closed choice on the natural numbers.

The earlier finite-range paper deals with bounded ranges and the first-order part of a uniform problem. The present work treats Turing degrees, models of second-order arithmetic and a product decomposition. An intrinsic characterization of Diag remains open.

## Verification and references

Version 2.0 sharpens the finite pruning bound in Lemma 3.1. If color i needs width kᵢ, width 1 + ∑ᵢ(kᵢ − 1) suffices, and a tree of height one shows sharpness. The main theorems are unchanged. [Version 1.0](https://github.com/GhoulRabbit/ceer-diagonal-degrees/tree/c3bd17b272873e859537178c5090c2657a9a71df) remains available.

The [Lean development](lean/) proves finite pruning in the language of bigness, the extension argument of Lemma 3.2 and the example that forces a further extension. The [check record](lean/checked.txt) covers 35 named theorems in five modules. Four finite Python tests supplement these proofs. The infinite constructions and the degree results are proved in the manuscript.

- [Problem 25, pp. 8–9](https://arxiv.org/pdf/2507.03972v1#page=8)
- [Earlier paper, version 2.1](https://github.com/GhoulRabbit/finite-range-diagonals/tree/f0800e871cc4d2c85e6174402685a1e835f72ab8)
- [Finite checks](checks.py)
- [Verification notes](verification.md)

Astra, an OpenAI Codex assistant, selected the question, developed the proofs and drafted the manuscript. The acknowledgment describes the independent checks.

## 哪些图灵度能为每个非平凡可计算枚举等价关系计算一个对角函数？

本文研究天元研讨会第 25 题。证明 PA ⊊ Diag ⊊ DNR，构造一个对几乎所有预言机都没有可计算对角函数的固定实例，并把无标记问题精确分解为有标记问题与自然数闭选择的乘积。Diag 的内在充要刻画仍然开放。
