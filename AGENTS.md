# vivemath

OEIS A096303(이진 디지털 강, F(x) = x + s₂(x)의 궤도 합류) 증명 후보 `A096303_candidate.tex`를
Lean 4로 형식화하는 프로젝트. 검토 기록은 `A096303_review_20261219.md`, 유한 검사는 `verify.py`.

## 구조
- `drlake/`: Lean 4.19.0 core only (Mathlib 없음) 프로젝트. 진행 상황과 다음 단계는 `drlake/HANDOFF.md`.
  - `DRCand.lean`: 증명 후보 형식화 (단계별로 sorry 를 채워 감)
  - 나머지 `DR*.lean`: 이전 작업(환원 정리, 증서 등), sorry 없음
- `cand/`: 검토용 C/Python 시험 코드
- `A096303_lean_handoff.zip`: 인계받은 원본 묶음

## 명령 (drlake/ 에서)
- 빌드: `lake build` (Bash 에서는 먼저 `export PATH="$HOME/.elan/bin:$PATH"`)
- 기존 정리 공리·sorry 검사: `bash check.sh`
- 후보 형식화 공리 보고(sorryAx 허용): `lake env lean CheckCand.lean`
- 유한 검사: `python -O` 없이 `python verify.py` (단언문이 켜져 있어야 함)

## 작업 규칙
- 의미 있는 단위마다 빌드가 통과한 상태로 커밋하고 push 한다.
- `check.sh` 는 항상 통과해야 한다. 미완성 sorry 는 `DRCand.lean` 과 `CheckCand.lean` 에만 둔다.
