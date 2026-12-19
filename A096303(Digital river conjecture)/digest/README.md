# A096303 Digest

[A096303_candidate.tex](../A096303_candidate.tex) (정리 1 및 명제 8)에 대한 독립 점검과 시각화 정리노트 작업공간입니다.

| 항목 | 파일 | 분량 / 상태 |
|---|---|---|
| **Digest 1** — Lean 4 압축·가독화 버전 | (예정) | 대기 중 ([drlake/DRCand.lean](../drlake/DRCand.lean) 완결 후 작성) |
| **Digest 2** — 직관 중심 요약 정리노트 | [digest2_summary.pdf](digest2_summary.pdf) · [md](digest2_summary.md) | **5쪽** (시각자료 10종) · 완료 |
| **Digest 3** — 완결형 압축 증명 노트 | [digest3_proof.pdf](digest3_proof.pdf) · [md](digest3_proof.md) | **9쪽** (시각자료 13종) · 완료 |
| PDF 생성 스크립트 | [build_pdfs.py](build_pdfs.py) | 순수 Python SVG + Chrome headless |

## 점검 현황
- **수학적 점검** (2026-12-19): 정리 1, 보조정리 2–6, 명제 7–8에서 결론을 막는 오류나 반례 없음.
  - 보조정리 2 비율 서술 보정: $H/4 > 2^{p-3}$ 기준($p=64$에서 `0.3047 < 1`, 즉 $2^{p-1}$ 대비 `0.0762 < 0.25`).
  - 보조정리 4 최소 여유 13 메모 반영($a=57, v_a=69 \to v_{64}=60 \to v_{994}=-3$; 원고 여유 16은 충분).
- **Lean 점검** ([drlake/HANDOFF.md](../drlake/HANDOFF.md) 기준): 현재 2단계(`descent_step` 대수 항등식) 진행 중. `drlake/` 형식화가 완결되면 전체 점검 후 Digest 1을 작성합니다.
