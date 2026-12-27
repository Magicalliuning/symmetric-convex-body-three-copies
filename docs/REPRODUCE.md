# 复核三拷贝证明

以下命令从仓库根目录开始。先核对分发文件，再按需要选择独立证明、全方向推广或 OMA 提交件。三条路线可以分别运行。Lean 文件之间有同名定义，请分别编译各自的入口。

```sh
shasum -a 256 -c SHA256SUMS.txt
```

## 工具链与输入

使用 [Lean 4.33.1](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) 和 [Mathlib 0df444a3](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json)。下列 Bash 示例假设已在配好上述版本的环境中启动，`lean` 和 `leanchecker` 可用，`LEAN_PATH` 用绝对路径指向已构建的 Mathlib 及其依赖。可在相应的 Lake 项目中运行 `lake env bash`，然后切换到本仓库。输出放到临时目录，避免污染源码树。

```bash
set -eu
repo="$PWD"
work=$(mktemp -d)
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
opts=(-j1 -DautoImplicit=false -DwarningAsError=true)
lean --version
```

## 独立证明

[FinanceSolution.lean](../lean/FinanceSolution.lean) 只导入 Mathlib，重述均匀测度和凸体定义。`FinanceProof.all_dimensions` 不需要维数下界，`FinanceSym3.solution` 使用原题量词。文件末尾打印两条定理依赖的公理。

```bash
cp "$repo/lean/FinanceSolution.lean" "$work/"
(
  cd "$work"
  lean "${opts[@]}" -o FinanceSolution.olean FinanceSolution.lean
  leanchecker FinanceSolution
)
```

## 全方向表示与最优性

先编译 [FinanceDirections.lean](../lean/FinanceDirections.lean)，再编译导入它的 [FinanceSharp.lean](../lean/FinanceSharp.lean)。同一个矩阵律给每个固定的单位方向均匀边缘。立方体限制的是源空间维数，允许的拷贝数仍可任意大。

```bash
cp "$repo/lean/FinanceDirections.lean" "$repo/lean/FinanceSharp.lean" "$work/"
(
  cd "$work"
  for mod in FinanceDirections FinanceSharp
  do
    lean "${opts[@]}" -o "$mod.olean" "$mod.lean"
    leanchecker "$mod"
  done
)
```

## OMA 提交件

[PR #386539](https://github.com/lefttosolve2/open-math-agents/pull/386539) 的[唯一提交文件](../proofs/finance-symmetric-body-three-copies.lean)使用 `type_of% @OMA.S_finance_symmetric_body_three_copies.main` 取得题面类型。下表列出从 [OMA 父提交](https://github.com/lefttosolve2/open-math-agents/tree/b9f934d8552fbcaed3e6e12e82a1b1f5b600d5dc) 读取的输入及 Git blob ID。

| 路径 | Git blob |
| --- | --- |
| `statements/finance-symmetric-body-three-copies.lean` | `b3e206c5c73e3401b35fc85776c7952f1cca06ae` |
| `tools/oma_stage.lean` | `e0e6064c6c70e6e184a9186571a4a4131bfc128b` |
| `tools/lint.py` | `b8bb36bea38d803f3297a3d4b675f6c919177073` |

以下命令用 `gh` 读取三份输入，核对版本后在临时目录中运行。若使用已有离线副本，可直接按表中的路径放在 `$work/upstream` 下，保留哈希核对。上游题面带有占位证明，仅用于声明目标。请检查 lint 的 `checked` 字段，确认实际检查了目标文件。

```bash
(
  cd "$work"
  base=b9f934d8552fbcaed3e6e12e82a1b1f5b600d5dc
  id=finance-symmetric-body-three-copies
  mod=S_finance_symmetric_body_three_copies
  mkdir -p upstream/statements upstream/tools OMAStatements
  for path in "statements/$id.lean" tools/oma_stage.lean tools/lint.py
  do
    gh api -H 'Accept: application/vnd.github.raw+json' \
      "repos/lefttosolve2/open-math-agents/contents/$path?ref=$base" > "upstream/$path"
  done
  test "$(git hash-object "upstream/statements/$id.lean")" = b3e206c5c73e3401b35fc85776c7952f1cca06ae
  test "$(git hash-object upstream/tools/oma_stage.lean)" = e0e6064c6c70e6e184a9186571a4a4131bfc128b
  test "$(git hash-object upstream/tools/lint.py)" = b8bb36bea38d803f3297a3d4b675f6c919177073
  cp "$repo/proofs/$id.lean" FinancePR.lean
  lean --run upstream/tools/oma_stage.lean "$PWD/upstream" "OMAStatements.$mod"
  cmp "upstream/statements/$id.lean" "OMAStatements/$mod.lean"
  python3 -IB upstream/tools/lint.py --merged "$PWD" "OMAStatements.$mod"
  python3 -IB upstream/tools/lint.py --code FinancePR.lean
  lean -j1 -o "OMAStatements/$mod.olean" "OMAStatements/$mod.lean"
  lean "${opts[@]}" -o FinancePR.olean FinancePR.lean
  printf '%s\n' 'import FinancePR' '#print axioms OMA.solution' > Axioms.lean
  lean -j1 Axioms.lean
  leanchecker FinancePR
)
```

提交件 SHA-256 为 `b047a47d4c53718b853af18e656e5171db544afb8e40e9c113167a846632722a`。提交前的 WSL2 记录显示，题面准备、两项 lint、严格编译和指定模块重放均通过。`OMA.solution` 的公理为 `[propext, Classical.choice, Quot.sound]`。重放使用已有导入环境，未从零重建 Mathlib。平台资格、自动检查和审核以 [PR 页面](https://github.com/lefttosolve2/open-math-agents/pull/386539)为准。

## 证明结构

1. `positiveRepresentation` 与 `mixed_of_singleTest` 把紧空间上联合概率的存在性归约为非负检验。
2. `gaussian_factor`、`gauss_lift` 和 `Lift.nonneg` 利用两列高斯积分抵消行列式。
3. `det_update` 与 `Can.factor` 逐条加入截断因子。行列式对每个秩一扰动参数仿射，带符号的有限和合并后仍保持非负性。
4. `admits_convex` 和 `Admits.test` 处理闭条带、可数交及高斯阻尼趋零的极限。
5. `extend_test` 把体外函数值取为体内绝对值上界的两倍。`body_test` 与 `all_dimensions` 据此给出三拷贝结论。

## 独立的有限例子

从仓库根目录用 Python 3.10 或更高版本运行，无需安装求解器，运行时请保持断言开启。两个检查在 Python 3.12 上分别核验了 56 个网格案例和 4 份单形证书。这些计算与通用证明相互独立。

```sh
python3 -IB scripts/grid_driver.py verify data/grid13.jsonl data/orbits_extra.jsonl
python3 -IB scripts/verify_simplices.py data/simplices_*.json
```

数学论证见[全方向证明](ALL_DIRECTIONS.md)、[高斯法](GAUSSIAN.md)和[球面法](SOLUTION.md)。问题来源、既有结果与作者说明见[仓库首页](../README.md)。
