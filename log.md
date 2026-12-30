# Work log

Times in UTC. Reports and file names refer to the versions of that time. The Gemini steps are recorded in `trace/`.

## 2026-12-29 08:03: Start
- Done by: Gemini Neon Medium. Read the problem page, which already listed the solutions #9667 and #9740 by title, and worked on the limit of e_n(d).

## 2026-12-29 13:00 to 20:06: Two internal reviews of the proof of the limit
- Done by: Gemini Neon Medium, separate sessions. Errors were found and corrected.

## 2026-12-29 20:13: Literature
- The limit had been proved before by Qian and Soga. The work turned to the case n = 2 that Soga left open.

## 2026-12-29 20:28 to 23:54: Proof for n = 2 and interval programs
- Done by: Gemini Neon Medium. Two internal reviews, then three rounds by GPT-6.3 Astra Light. A claimed interval for d was partly wrong and was replaced by [0.1143, 0.1158].

## 2026-12-29 23:55 to 2026-12-30 02:00: Lean code
- Done by: Gemini Neon Medium. Scope in `lean/README.md`.

## 2026-12-30: Paper
- Done by: Claude Opus 5.6. Reran the programs and the Lean code, wrote the existence proof for the optimal reversal and the floating-point check, drafted the paper. Lean names were changed, and an unused file on another proof of the reversal bound was left out.
- `audit/claude_lemma_3_1.md`: check of Lemma 3.1(1) in a separate session. No error found.
- `audit/codex_full_review.md`: review of the full text, the programs and the Lean statements by GPT-6.3 Astra Light. No error in the main argument; several small gaps, which were then filled. `check_constants.py` was added.
- `audit/codex_second_review.md`: review of the changed passages by GPT-6.3 Astra Light. No error in the proof; one wrong statement about the programs, corrected.
- Labels printed by `verify_proof.py` and `verify_n2_strict.py` were changed to agree with the paper. The computations are the same.
- Final version: one sentence was added to the caption of Figure 1, saying that the wall is drawn slightly outside the unit circle. Nothing else in the paper was changed.

## 2026-12-30: Version 1.0.1
- The AI review by Physics Commons (Claude Sonnet 5.6) of version 1.0.0 (issue #14639) noted that e_1(d) - 2A is tiny and that Figure 1(b) suggests a larger gap.
- Done by: Claude Opus 5.6. Repeated the computation (`checks/compressed_reversals.py`), added a paragraph on the size of the gap, and changed the abstract, the caption of Figure 1 and Section 6.3. The theorem and the proof are unchanged.
