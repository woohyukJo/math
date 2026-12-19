# A096303 Lean 형식화 인계 메모 (2026-12-19)

## 현재 상태
- Lean 4.19.0, core only (Mathlib 없음). `./check.sh`로 빌드 + 공리 보고 + sorry 검사.
- 순수 논증 정리: 공리 propext, Classical.choice, Quot.sound만 사용.
- `native_decide` 증서(cert64, descent_1024, verified_below, verified_below_tower)는
  `Lean.ofReduceBool`이 추가로 붙음.
- 핵심 연결점: `DRLap.lean`의 `conjecture_of_scales`
  (무한히 많은 척도에서 증서 ⇒ ConjectureA).
- `DRDensity.lean`: 자연밀도 경로(정리 A ⇒ B, C)의 이산 뼈대. 정리 A는 가정.

## 다음 목표: 증명 후보(A096303_candidate) 형식화
권장 순서
1. 최상위 뼈대: 5절 결론("[1, N]의 모든 궤도가 한 점 공유", N = (4a+1)A², h = K_r)
   ⇒ `conjecture_of_scales`에 연결. 명제 7, 보조정리 2–6은 처음엔 `sorry`/가정.
2. 명제 7 (P₀(K_r) ⇒ P₀(K_{r+1}), P₁(K_{r+1})), 대수 항등식부터.
3. 보조정리 2, 3 (G = 누적최대 F를 쓴 비교 과정), 보조정리 6.
4. 보조정리 4 (대각선 복귀; 가장 큼), 보조정리 5.
5. 유한 검사: 먼저 native_decide로 완성 → 이후 커널 `decide`로 교체해
   `Lean.ofReduceBool` 제거. 가장 무거운 것은 기초 P₀(1024)
   ([-4096, 8192]의 12,289 상태, t = 32768 … 22755에서 {962}로 수렴).

## 진행 기록
- 2026-12-19 1단계 완료: `DRCand.lean` (lakefile 등록), 공리 보고는 `CheckCand.lean`
  (`check.sh`는 이 파일을 안 읽으므로 sorry가 있어도 기존 검사는 통과).
  - 증명됨(sorry 없음): `le_Ktow`, `le_NN`, `onRiver_trans`, `conjecture_of_commonPoints`,
    그리고 구멍들로부터 `descent`, `descent_one`, `common_point`, `conjecture : ConjectureA`.
  - 구멍(sorry): `descent_base`, `descent_step` (명제 7), `two_intervals` (5.1절, 띠 eq. band 도달),
    `third_interval` (5.2절, P₁(h) ⇒ 공통점).
  - 보조정리 2–6은 진술 초안만(`revlem_*`, `asc`, `return_diag`, `cap`, `special`), 아직 미사용.
  - `conjecture_of_scales` 대신 "구간 [1,N]의 공통점 ⇒ ConjectureA"로 직접 연결했다
    (BoxMerge를 거칠 필요가 없음).
  - `signedStep` 정의는 verify.py `base`와 대조함: t = 32768…22755 후 표본 시작점 모두 962.
- 2026-12-19 2단계: 명제 7 귀납 단계 `descent_step`을 증명함. 남은 구멍은 해석 부분 하나:
  - `signed_window` (sorry): K = K_{r+1}에서 P_e(K)의 모든 시작점이 시각 t = K/2 + 2^{D/2}
    (D = K_r)에 K + z, −(8D)^10 ≤ z ≤ 20D 에 있음. 원고의 "Initial reduction",
    "Two successive intervals"(식 near까지), "Exact descent"의 w ≤ H^9, z ≤ 12k 한계를 묶은 것.
    3–4단계에서 보조정리 2–6으로 채울 대상.
  - 증명됨: `descent_identity` (t = 2^D + u에서 K = 2^{D+1} 근처의 점화식 = 매개변수 D의 점화식),
    `signedSeg_conj` (상태가 작게 유지되는 동안 구간 전체에서 켤레), `signedStep_near`
    (한 걸음 이동 ≤ D, 조잡한 한계로 충분), `window_size`, `Ktow_pow` (K_r = 2^d, d ≥ 10),
    `signedSeg_split`, `descent_step_e`.
  - 두 구간용 항등식도 미리 증명: `time_digit` (s(t−1) = 1 + k − s(n)), `inner_identity`,
    `reset_identity`, `above_identity` (식 inner/reset/above).
  - `descent_base` (P₀(1024))는 여전히 sorry (5단계 유한 검사 대상).

## 검토에서 확인된 사실
- 유한 계산 전부 재현: 역순 표 끝값 384/3898/1657/2681/10987, 정방향 귀환 지수,
  carry(32 ≤ k < 4096) 최소 여유 12, 선행자 표 {64},{66},{67,68},{67,68},{69}×3,∅,
  early 21건(109 이내), 기초 {962}(t = 22755), t = 1에서 1058.
- 보조정리 4: 여유 16 충분, 최소 필요 여유 13 (a = 57, v = 69는 v_994 = -3).
- 주의할 곳: 재표기 시 시각이 q − 1로 되돌아감; 셋째 블록 최초 진입점을
  (21)의 점으로 착각하면 음수 경우 누락; t = 2^{h/2} 갱신 직전부터 P₁ 적용.

## cand/ 디렉터리
검토용 C/Python 시험 코드 (base.c/base2.c: 기초 계산, l2.c: 보조정리 2 표,
l3.c: 보조정리 3 + carry, l4.c/l5.c: 보조정리 4/5 무작위 시험, pe.c: 작은 K의 P_e,
small.py: 선행자 표와 early 검사, m13.c: 여유 12/13 경계).
