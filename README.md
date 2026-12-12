# Odd greedy fractions: arbitrarily long 43 ↔ 26 prefixes

**Finite result only. [Erdős Problem #282](https://www.erdosproblems.com/282) remains unresolved here.**

For each positive integer **N**, one can choose a proper positive rational with
odd denominator whose first **2N** odd-greedy subtractions leave positive
remainders. Their reduced numerators, including the starting fraction, are

> 43, 26, 43, 26, …, 43.

The starting fraction **can depend on N**. This is not a single fraction that
alternates forever. The numerators repeat; the fractions do not.

For example, starting at 43/15273, subtracting 1/357 and then 1/69905 gives
26/1817487 and then 43/127051428735. These are the actual greedy choices.
For the proof, the exact parameter classes and the distinction between finite
and infinite runs, see [the research note](paper/NOTE.md).

**中文摘要。** 任给正整数 N，都能选出一个奇分母真分数，使奇数贪心算法在前
2N 步中不归零，约分后的分子在 43 与 26 之间交替。**不同 N 可以用不同的起点**，
并未找到一条永不终止的轨迹，也没有解决母题。

## Reproduce

From the repository root, with Python 3 and Lean's toolchain manager installed:

~~~sh
python3 verification/cylinders.py
cd lean
lake exe cache get
lake build
~~~

The manifest pins Lean and Mathlib v4.33.1. The cache step is for a fresh
checkout. [Lean output](verification/lean-check.txt) and [exact test
output](verification/python-check.txt) are included. For a file-integrity
check run `sha256sum -c SHA256SUMS` from the root.

- [Lifting.lean](lean/Lifting.lean) proves the general residue lifting theorem.
- [Return.lean](lean/Return.lean) checks the four branches of the return map.
- [Greedy.lean](lean/Greedy.lean) proves reducedness, least odd choice,
  exact subtraction and exclusion of earlier denominators. The main theorems
  are `OddLift.itinerary` and `OddLift.arbitrary_length`. They use an integer
  formulation rather than importing or claiming the open declaration.
- [cylinders.py](verification/cylinders.py) independently reconstructs finite
  inputs and checks the small cases with exact fractions. Its 50-round test
  uses residue transport, not expansion of doubly exponential denominators.

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481) · MIT.
AI-assisted research, writing and formalization. No priority or peer-review
claim is made.
