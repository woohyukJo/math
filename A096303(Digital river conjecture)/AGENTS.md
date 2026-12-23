# A096303 (Digital river conjecture)

OEIS A096303(이진 디지털 강, F(x) = x + s₂(x)의 궤도 합류) 증명 후보 `original(astra)/A096303_candidate.tex`를
Lean 4로 형식화한 것. 아래 경로와 명령은 모두 이 폴더 기준이다.

## 구조
- `lean/`: Lean 4.19.0 core only (Mathlib 없음) 프로젝트. 진행 상황과 다음 단계는 `lean/HANDOFF.md`.
  - `Statement.lean`: 명제만 담은 파일 (코어만, 증명 없음). `Main.lean` 이 이를 증명한다.
  - `DRCand.lean` 과 그 아래 `DRSigned`·`DRDescent`·`DRBase`·`DRTwo`·`DRMid`·`DRCap`·`DRReturn` 등:
    증명 후보 형식화 (sorry·native_decide 없음, 공리는 propext·Classical.choice·Quot.sound).
    round 3(`original(astra)/improvement_attempts/round3`)의 논증을 따른다.
  - `DRPhase`·`DRCert`·`DRLap`·`DRDensity`: 이전 작업(환원 정리, 증서 등), 후보 증명은 쓰지 않음
- `generalization/`: 일반 진법 연구. 주제별 폴더(`base03/`…`base10/`, `power_family/`, `zero_cycle/`, `all_bases/`) 안에
  `lean/`·`papers/`·`notes/` 를 둔다. 규칙은 `generalization/AGENTS.md`.
- `original(astra)/`: 처음 받은 원문 (수정하지 않고 보관). `A096303_candidate.tex`(증명 후보), `verify.py`(유한 검사),
  `improvement_attempts/round3/`(유한 표 없이 논리로 닫은 3차 개선안)
- `handoff/A096303/`: 인계 묶음 zip 을 푼 내용 (zip 자체는 git 이력에만 남김).
  후보 PDF, 검토 기록 `b5b808d0-A096303_review_20261219.md`, 시험 코드 `cand/`, 초기 `drlake/` (지금의 `lean/` 이전 이름)
- `digest/`: round 3(`A096303_research.tex`) 기준 2진법 증명 동반 해설서 (`A096303_guide.md`, `A096303_guide.pdf`, `build_guide_pdf.py`; `_build/`는 `.gitignore` 처리)
- `legacy/digest_round1/`: 이전(round 1, `K₀ = 1024`·`native_decide` 포함) digest 보관본 (`digest1/` Lean 완결판, 요약·증명·논문 PDF/TeX/MD, 생성 스크립트; 빌드 캐시 `_build/`·`.lake/` 제거됨)

## 명령 (lean/ 에서)
- 빌드: `lake build` (Bash 에서는 먼저 `export PATH="$HOME/.elan/bin:$PATH"`)
- 공리·sorry 검사 (최종 정리 `A096303.statement` 포함): `bash check.sh`
  결과는 `lean/axioms.txt`(Check.lean), `lean/axioms_cand.txt`(CheckCand.lean)에 저장되고 함께 커밋한다.
- 후보 형식화 세부 공리 보고: `lake env lean CheckCand.lean`
- 유한 검사 (이 폴더에서): `python -O` 없이 `python "original(astra)/verify.py"` (단언문이 켜져 있어야 함)

## 작업 규칙
- `check.sh` 는 항상 통과해야 한다. sorry 는 두지 않는다.
- 빌드 경고(미사용 변수, `exponent … exceeds the threshold`)를 남기지 않는다. 큰 거듭제곱은 `pow2_mono (a := …) (b := …)` 처럼 지수를 명시하고, 불가피하면 해당 정리에만 `set_option exponentiation.threshold` 를 둔다.
