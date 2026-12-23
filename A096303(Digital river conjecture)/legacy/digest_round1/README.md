# A096303 Digest

[A096303_candidate.tex](../../original(astra)/A096303_candidate.tex) (정리 1 및 명제 8)에 대한 독립 점검과 시각화 정리노트 작업공간입니다.

| 항목 | 파일 | 분량 / 상태 |
|---|---|---|
| **Digest 1** — Lean 4 독립 완결판 | [digest1/](digest1/) ([Check.lean](digest1/Check.lean)) | **6,079줄** (소스 13파일, `lakefile`·`Check` 제외; `drlake/` 전체 6,556줄) · **`sorry` 0개 · `sorryAx` 0개** · `lake build` 및 공리 검증 통과 |
| **Digest 2** — 직관 중심 요약 정리노트 | [digest2_summary.pdf](digest2_summary.pdf) · [md](digest2_summary.md) | **5쪽** (시각자료 10종) · 완료 |
| **Digest 3 (영문 정식 논문)** — 투고체 LaTeX + 렌더링 PDF | [digest3_paper.pdf](digest3_paper.pdf) · [digest3_paper.tex](digest3_paper.tex) | **14쪽** (KaTeX 수식 조판, 정적 검증 통과) |
| **Digest 3 (정리노트)** — 완결형 압축 증명 노트 | [digest3_proof.pdf](digest3_proof.pdf) · [md](digest3_proof.md) | **9쪽** (시각자료 13종) · `md`는 요청대로 유지 중 |
| PDF 생성 스크립트 | [build_pdfs.py](build_pdfs.py) · [render_paper_pdf.py](render_paper_pdf.py) | 순수 Python SVG / KaTeX + Chrome headless |

## 점검 현황
- **수학적 점검** (2026-12-19): 정리 1, 보조정리 2–6, 명제 7–8에서 결론을 막는 오류나 반례 없음.
  - 보조정리 2 비율 서술 보정: $H/4 > 2^{p-3}$ 기준($p=64$에서 `0.3047 < 1`, 즉 $2^{p-1}$ 대비 `0.0762 < 0.25`).
  - 보조정리 4 최소 여유 13 메모 반영($a=57, v_a=69 \to v_{64}=60 \to v_{994}=-3$; 원고 여유 16은 충분).
- **Lean 점검 (완료 — `sorry` 0개)**: `digest/digest1/`은 Lean 4.19.0 core-only(Mathlib 없음) 독립 프로젝트로 `Core`·`Compare`·`Tables`·`Diag`·`DiagChecks`·`Return`·`Late`·`Cap`·`BaseLib`·`Base`·`Descent`·`Embed`·`Cand` 전 모듈이 **`sorry` 0개**로 `lake build` 통과함.
  - [Check.lean](digest1/Check.lean) 실행 결과, 최상위 정리 **`DR.Cand.conjecture`** 를 포함한 **모든 50개 검사 항목에서 `sorryAx` 없음** 확인:
    `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]` (`Lean.ofReduceBool`는 `native_decide` 유한 검사 한정).
  - 기존 `drlake/`의 미완 정리 5개(`cap`, `descent_base`, `signed_window`, `two_intervals`, `third_interval`)를 원문(`A096303_candidate.tex`) 기준으로 전부 독립 형식화해 완결했으며, `drlake/`는 건드리지 않았음.
