# A double-reversal phase for a closed elastic wire in a disk

[![Verify](https://github.com/ssong26/Elastic_Wire_Reversal/actions/workflows/verify.yml/badge.svg)](https://github.com/ssong26/Elastic_Wire_Reversal/actions/workflows/verify.yml)

Siyuan Song. Paper: [`paper/elastic_wire_reversal.pdf`](paper/elastic_wire_reversal.pdf), source [`paper/elastic_wire_reversal.tex`](paper/elastic_wire_reversal.tex).
Problem: [Physics Commons PC-90989](https://github.com/OpenRSI-Foundation/physics-commons/issues/8885), posed by X. Zhang and Z. Cui.

## Result

A closed inextensible wire of length 2πn + d lies in the closed unit disk. It may cross itself. Let e_n(d) be its least bending energy ∫κ² ds minus its length, let C_n(d) = 4π − 2d + (2π − d)²/(2πn + d) be the value of a circle traversed n + 1 times, and let A be the least value of ∫(κ² − 1) ds over arcs in the disk that leave the wall counterclockwise and return to it clockwise.

**Theorem.** For every d in [0.1143, 0.1158],

    e_2(d) = 2A < min{ e_1(d), C_2(d) }.

For these d every minimiser has turning number 0 and consists of two such arcs and two wall arcs of equal length.

So the formula e_n(d) = min{e_1(d), C_n(d)}, which Y. Soga proved for n ≥ 3 ([#9740](https://github.com/OpenRSI-Foundation/physics-commons/issues/9740)), is false for n = 2. Soga proved e_2(d) = min{e_1(d), C_2(d), 2A} and left open whether 2A is ever strictly the smallest.

The original question of PC-90989, the limit of e_n(d) as n → ∞, was answered before by Q. Qian ([#9667](https://github.com/OpenRSI-Foundation/physics-commons/issues/9667)) and by Soga. It is not claimed here. The gap is very small: numerically, e_1(d) − 2A is less than 2·10⁻⁶ for these d. The exact set of d on which 2A is strictly smallest is not determined.

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `checks/` | `check_constants.py`, `verify_proof.py` and `verify_n2_strict.py` belong to the proof; `independent_check.py`, `compressed_reversals.py` and `figure_data.py` are floating-point computations and do not |
| `outputs/` | outputs of `run_checks.sh` |
| `lean/` | Lean 4 check of some algebraic and arithmetic steps; see [`lean/README.md`](lean/README.md) for the scope |
| `trace/` | record of the Gemini sessions, private data removed |
| `audit/`, `log.md` | reports of the AI reviews and work log; they refer to earlier versions of the paper |

## Reproduce

    pip install -r requirements.txt    # only for the floating-point programs
    sh run_checks.sh                   # about 2 minutes
    cd lean && lake build              # Lean 4.37.1, no Mathlib

## AI use and review status

The author chose the problem and the direction of the work. The mathematics was found by AI systems. Gemini Neon Medium found the proof and wrote the interval programs and the Lean code. GPT-6.3 Astra Light proposed the interval for d, reviewed the proof in several rounds, and proposed the proof that the optimal reversal is unique. Claude Opus 5.6 wrote the existence argument in Lemma 3.1(1), the constants check and the floating-point programs, and drafted the paper. The author checked the overall logic and whether the statements express what is proved, but not the details of the estimates, the programs or the Lean code. The full statement is in the paper. The paper has not been peer reviewed.

## Licence

Code (`lean/`, `checks/`, scripts): Apache-2.0, see [`LICENSE`](LICENSE). Paper and outputs: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
