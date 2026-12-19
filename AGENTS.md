# math

여러 수학 증명(주로 Lean 4 형식화)을 모아 두는 저장소. 증명마다 루트 아래 폴더 하나를 쓴다.

## 폴더
- `A096303(Digital river conjecture)/`: OEIS A096303 이진 디지털 강 추측의 증명 후보 형식화 (Lean 4 core).
  세부 구조·명령·규칙은 그 폴더의 `AGENTS.md`.

## 공통 규칙
- 새 증명은 루트 아래 `<번호나 이름>(<짧은 설명>)/` 폴더로 만들고, 그 안에 `AGENTS.md`(내용)와
  `CLAUDE.md`(`@AGENTS.md` 한 줄)를 둔다. 받은 원문은 수정하지 않고 따로 보관한다.
- 의미 있는 단위마다 빌드·검사가 통과한 상태로 커밋하고 push 한다.
- Lean 은 프로젝트마다 자체 `lean-toolchain`·lakefile 을 둔다 (Mathlib 사용 여부도 프로젝트별).
