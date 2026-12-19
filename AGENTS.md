# vivemath

OEIS A096303(이진 디지털 강, F(x) = x + s₂(x)의 궤도 합류) 증명 후보 `original(astra)/A096303_candidate.tex`를
Lean 4로 형식화하는 프로젝트. 처음 받은 자료는 모두 `original(astra)/` 아래에 있다.

## 구조
- `drlake/`: Lean 4.19.0 core only (Mathlib 없음) 프로젝트. 진행 상황과 다음 단계는 `drlake/HANDOFF.md`.
  - `Statement.lean`: 명제만 담은 파일 (코어만, 증명 없음). `Main.lean` 이 이를 증명한다.
  - `DRCand.lean` 과 그 아래 `DRSigned`·`DRDescent`·`DRTwo`·`DRCap`·`DRReturn` 등: 증명 후보 형식화 (sorry 없음)
  - `DRPhase`·`DRCert`·`DRLap`·`DRDensity`: 이전 작업(환원 정리, 증서 등), 후보 증명은 쓰지 않음
- `original(astra)/`: 처음 받은 자료 (수정하지 않고 보관)
  - `A096303_candidate.tex`: 증명 후보 원문, `verify.py`: 유한 검사
  - `handoff/A096303/`: 인계 묶음 `A096303_lean_handoff.zip`을 푼 내용 (zip 자체는 git 이력에만 남김)
    (후보 PDF, 검토 기록 `b5b808d0-A096303_review_20261219.md`, 시험 코드 `cand/`, 초기 `drlake/`)

## 명령 (drlake/ 에서)
- 빌드: `lake build` (Bash 에서는 먼저 `export PATH="$HOME/.elan/bin:$PATH"`)
- 공리·sorry 검사 (최종 정리 `A096303.statement` 포함): `bash check.sh`
- 후보 형식화 세부 공리 보고: `lake env lean CheckCand.lean`
- 유한 검사 (저장소 루트에서): `python -O` 없이 `python "original(astra)/verify.py"` (단언문이 켜져 있어야 함)

## 작업 규칙
- 의미 있는 단위마다 빌드가 통과한 상태로 커밋하고 push 한다.
- `check.sh` 는 항상 통과해야 한다. sorry 는 두지 않는다.
- 빌드 경고(미사용 변수, `exponent … exceeds the threshold`)를 남기지 않는다. 큰 거듭제곱은 `pow2_mono (a := …) (b := …)` 처럼 지수를 명시하고, 불가피하면 해당 정리에만 `set_option exponentiation.threshold` 를 둔다.
