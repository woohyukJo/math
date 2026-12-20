# A096303 Lean 형식화 인계 메모 (2026-12-20)

## 현재 상태
- 증명 후보 형식화 완료: `Statement.lean`의 명제를 `Main.lean`의 `A096303.statement`가 증명
  (sorry 없음, native_decide 없음, 공리 propext, Classical.choice, Quot.sound만).
  round 3(`original(astra)/improvement_attempts/round3`)의 논증으로 유한 표를 대체함 (아래 7).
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

- 2026-12-19 3단계 완료: 보조정리 2, 3, 6을 sorry 없이 증명 (유한 검사만 `Lean.ofReduceBool`).
  - `DRCompare.lean` (precompiled): `G`와 특성화, `pivot`(식 pivot), 역순 과정 `runW`와 단어 분할
    (`runW_first/second`), 고정점 표 건전성 `TableSpec.sound`/`checkRev_sound`, `rev_dominate`
    (pivot 지배), 정방향 과정과 배가 논증(`FwdRet.double/all`, `fwdOk_sound`), `asc_step`의 재료,
    일반부 `revlem_large` ((B) `rev_descend`: 깊이 n ≥ (3l+10)/2에서 2^l 걸음 안에 바닥 도달,
    `sumS_le`: Σ_{j<a} s(j) ≤ la/2, (C) `rev_depth`, (D) `rev_linear`, `rev_floor`,
    `rev_step_exp`: l → ⌈7l/4⌉, `eseq_bound`/`pow_final`: p+2번 뒤 지수 ≤ H/4).
  - `DRTables.lean`: 표 5개(`revlem_table`, 끝값 384/3898/1657/2681/10987 재현)와 정방향 14개
    (`asc_small`, p = 2..15) native_decide.
  - `DRCand.lean`: `revlem_mid` (P = max(8192,H) 이상 최소 2거듭제곱 pivot + R₂(128) ≤ 4096),
    `asc_step`/`asc` (p ≥ 16: pivot 2^{3p−1}, J = 6p'+2, 강귀납), `special` (r=0 표, r=1 pivot+R₂(1028),
    r≥2 pivot+일반부).
  - 원고 대비 차이: 보조정리 3의 J를 원고의 3p−1−⌈log 8p⌉ 대신 6p'+2로 잡음 (마지막 L걸음에서
    s(t) ≥ 3p'+2가 필요해서; p ≥ 16에서 7p'+4 ≤ 3p로 첫 교차 조건 성립). 보조정리 2 일반부의
    지수 반복은 ⌈7l/4⌉로 올림까지 추적 (4^t(3l_t+4) ≤ 7^t(3p+4)).
  - 남은 구멍: `descent_base`, `signed_window` (5b 이후)
    (`return_diag`, `cap`은 4c, 4d에서 완성).

- 2026-12-19 4단계 시작 (4a): `DRDiag.lean` (precompiled), `DRDiagChecks.lean`.
  - diag 점화식 `diagStep`/`diagRun`을 DRCand에서 옮김. 국소 틀 C = Q·2^{k+1} + 2^k에서
    식 cliff/below/after 항등식 증명 (`diag_cliff`, `diag_below`, `diag_after_pos/nonpos`), `diag_diagonal`.
  - 유한 검사의 의미를 Prop으로 정의하고 건전성 증명 + native_decide:
    `CarryGap k` (식 R/gap, `carry_all`: 32 ≤ k < 4096; 최소 여유 12, k = 32 재현),
    `EarlyExit` (`early_all`), 역상 표 `predSet` (`inv_table`), `CapLeaf 16/17` (`cap_16/17`;
    끝값 32767, 65535 재현). G는 `w17`(= wmax · 17, irreducible)로 계산.
- 2026-12-19 4b: 식 gap을 모든 k ≥ 32에서 증명 (`carry_gap`).
  - `carry_dom`: pivot D = Q·2^a (Q ∈ {1,3}, k ≤ D ≤ 1.5k)에서 R − 1 − D 를 바닥 log₂k + 4,
    계수 1의 역순 과정이 같은 시각마다 지배. 시각 k+15..0을 포함하는 깊이 n 단어의 상태로
    비교하므로 원고의 "구간 시작점 H" 논법이 따로 필요 없음. `carry_bound`가 보조정리 2의
    세 경우(표/중간/일반부)로 8B ≤ k를 줌. `carry_large` (k ≥ 4096) + `carry_all` (native).
  - `diagStep_shift`/`diagRun_shift`: 공통 접두 Q·2^{k+1} 평행이동. `cliff_checkpoint`: u ≥ k−1 또는
    z ≥ k−2면 다음 시각이 체크포인트.
  - `short_all` (native): 국소 틀 C = 2^k (k ≤ 31), 손실 입력 3041건 재현, 지연 ≤ 36,
    C+5 이전 체크포인트, 예외는 k=6, (64,60), (u,z) = (1,0)에서만.
  - 남은 4단계: 체크포인트 전역 구성과 예외 상태 배제 (보조정리 4 본체: 우선 규칙, R 과정으로
    r_C ≤ R_* 지배, C+5 이전 체크포인트, escape 논법), 보조정리 5 (`cap`), late-start 추정.
- 2026-12-19 4c: 보조정리 4 완성 (`DRReturn.lean`, `return_diag`는 sorry 없음).
  - 틀 `IsFrame e v Q k` (C = Q·2^{k+1} + 2^k, e = C − u, v = C + z): 존재(`frame_exists`, C + 2^k ≤ 2^m),
    유일성(`frame_unique`), 내부에 2^{k+1}의 배수 없음(`frame_no_mult`).
  - 우선 통로 `priority_pass` (k ≥ 32, u ≤ k+16, v_{i+1} < C): 식 R을 시각 u−1에서 잘라
    (`carryFrom_split`) cliff/below로 C까지 지배(`pass_dom`), 식 gap으로 C, C+1, C+2, C+5 중
    체크포인트. 중간 상태는 모두 C ± 2^k 안. 왼쪽 하한 (k+15) + (k+16)(k+2) < 2^k (`quad_lt_pow`).
  - 작은 통로 `small_pass` (k < 32, 첫 걸음 손실): `short_all`을 평행이동해 적용.
  - 이력 불변식 `Hist`: 지나온 각 시각 e는 (지연 (0,36]) ∨ (2^32 배수 + 5 이내에서 끝나는
    우선 통로 내부) ∨ (우선 규칙이 적용되지 않은 체크포인트). `escape`(역상 표로 e ∈ [D+56, D+62],
    시작 여유 16 사용) + `no_exception`: 세 경우 모두 모순 (세 번째는 틀이 C' ≥ D+128,
    k' ≥ 61, u' ≤ k'이 되어 우선 규칙이 적용됐어야 함; 원고의 k'+11 대신 k').
  - `return_core`: 체크포인트에서 B − t에 대한 강귀납. 원고 가정 m ≥ 32는 쓰이지 않아 뺌
    (C + 5 < B는 C + 2^k ≤ B와 k ≥ 3에서 나옴).
  - 남은 4단계: 보조정리 5 (`cap`)와 late-start 추정.
- 2026-12-19 4d: 보조정리 5 완성 (`DRCap.lean`, `cap`은 sorry 없음). 4단계 끝.
  - 보조정리 3(`asc_step`, `asc`)을 DRCand에서 `DRCap`으로 옮김 (cap이 쓰므로).
  - 보조정리 4 일반화: 예외 배제를 가정 `NoExc`로 뺀 `return_core`/`return_from`, 식 diag가
    a 이전 lo부터 성립할 때의 `no_exception_gen` (escape 시각 e ∈ [lo, a)는 `hearly`로 배제).
  - 허용 접두 `Adm n` (홀수, 모든 잘림 n/2^l의 끝자리 0이 하나 이하 = 연속 0 없음), `adm_one`,
    `adm_four` (4n+1), `s2_sub_adm` (d < 2^l이면 s(n−d) ≤ s(n)+l), `G_pred_adm`
    (G(P−1) ≤ P − 2 + s(n) + k; 원고는 등호지만 상계만 필요).
  - 잎 k = 16, 17: `leaf_below` (블록 안 v_i < i; 보조정리 4 일반형, 앞선 escape는 v_e < e+16과
    G(P−1)로 v_{e+1} ≤ D+k < D+60), `capGo_snoc`, `leaf_mid` (cap 검사 `CapLeaf`와 연결).
  - late start: `late_start` (FwdRet 0 H M J, b ≥ J면 2^b부터 바닥 H로 재시작한 diag 과정이
    여러 블록에 걸쳐 M 이하), `asc_ret` (p ≥ 2, b ≥ 6p+3이면 보조정리 3 과정이 2^b에서 바닥으로;
    마지막 H³ 시각에서 s(i) ≥ b − 3p), `late_params` (p = ⌊log(k+1)⌋+1; p = 5는 표 지수 9,
    6 ≤ p ≤ 15는 표 지수를 p+6으로 올림, p ≥ 16은 6p+3).
  - `mid_step` (k ≥ 18): 첫 교차는 2^{k−4−p} 이후, 이후 초과분은 late start로 ≤ H³ ≤ M/4.
    `mid_all` (k ≥ 16, 2단계 귀납), `cap_of` (P = M = B/2, n = 1).
  - 4단계 남은 것 없음. 남은 구멍: `descent_base`, `signed_window`, `two_intervals`, `third_interval`.
- 2026-12-19 5a: §5.2 `third_interval` 완성.
  - 물리 점을 T·A² + jA + y (T = 4a+3 = 2^{c+1} − 1)로 쓰면 강 한 걸음이 정확히 식 signed
    (K = h, e = 1, t = A − j)의 한 걸음 (`phys_step`, 접두 자릿수 합 `s2_rowpre`). j = 0, y < 0
    (둘째 구간의 끝)도 s(A) = 1 덕분에 같은 식이라, 원고의 "첫 걸음 따로 계산"이 필요 없음.
  - `rows_dom`: 첫 걸음 뒤 h 초과분은 역순 과정 (바닥 k, 계수 1, Lemma 6의 R₁(k) ≤ 1.8k)이,
    음수 좌표 w = −1 − y는 Lemma 3 과정 (바닥 2h)이 행 전체에서 지배. 그래서 모든 행에서
    −1 − (2h)³ ≤ y ≤ h + 1.8k ⊂ (−A, A) (물리 식 유효), 행 A − U에서 P₁(h) 입력 범위.
  - `third_common` (k에 대해 일반형) → `third_interval`. Lemma 6 (`special`)을 5절 앞으로 옮김.
- 2026-12-19 5b: §5.1 `two_intervals` 완성 (`DRTwo.lean`, 일반형 `two_common`). 5절 끝.
  - 첫째·둘째 구간 접두 4a+1 = 2^{c+1} − 3, 4a+2 = 2(2^c − 1)의 자릿수 합이 모두 c라서,
    행 q의 양수 좌표 v (점 P·A² + qA + A − 1 − v)는 시계 q, 음수 좌표 w (점 P·A² + qA − 1 − w)는
    시계 q − 1로 둘 다 식 diag를 따름 (`pos_step`, `neg_step`). 부호 전환·행 넘김은 항등식.
  - `pos_exc`: 양수 진입 y ≤ h → 행 A (y ≤ h + B, 초과분은 역순 과정 R₁(k) ≤ B가 지배) 또는
    다음 음수 진입 w ≤ h. `neg_exc`: 음수 진입 → 양수 진입 / 행 넘김 음수 진입 / 행 A까지 지속.
  - `gen1` (남은 행 수에 대한 강한 귀납): 행 A 지속 시 한 걸음 더. 늦은 시계(≥ 2^{6k+3})면
    late start로 ≤ h³, 이르면 [A/2, A]를 덮으므로 Lemma 5 (`cap_of`)로 ≤ 7A/8.
  - late start 강화: 블록 끝 한 걸음 전에도 2^p로 복귀 (`asc_ret_early`), 임의의 늦은 시계에서
    시작해도 지배 (`late_bound`, `late_bound_end`). `gen2`의 지속 음수는 행 A에서 ≤ h.
  - 둘째 구간 시작: 행 0, y ≥ A/8 − 1은 Lemma 4 (증가량 ≤ h + 1이라 첫 진입이 이미 늦음);
    작은 양수는 행 ≤ 3에서 음수 (`small_neg`), 그 뒤 w ≥ i면 Lemma 4, 아니면 검사 early
    (`early_to_late`). 진입: x ≤ N은 s(x) ≤ 2c라 N + [0, 2c]에 들어감 (`entry_reach`).
  - 원고와 다른 점: 행 A에서 y = −1이 되는 경우(v_A = A)는 한 걸음 더 가서 y = h − 2로 처리.
  - 남은 구멍: `descent_base`, `signed_window` (명제 7).

- 2026-12-19 6: 구멍 이식과 정리. `DR.Cand.conjecture`와 `A096303.statement`에 sorry 없음.
  - `descent_base`, `signed_window`를 `digest/digest1`(BaseLib, Base, Descent)에서 `DRDescent.lean`으로
    이식. 명제가 글자 그대로 같았고, `cmpStep`→`revStep`, late start 복귀는 `asc_fwd`로 연결.
  - DRCand를 쪼갬: `DRSigned`(기호, 부호 점화식, 하강 항등식, 보조정리 6, 보조정리 4·5 원고 형태),
    `DRDescent`, `DRCand`(조립).
  - `Statement.lean`(코어만, 증명 없음) + `Main.lean`(`A096303.statement`). `check.sh`가 이것도 검사.
  - 빌드 경고 0: 미사용 가설 삭제(`family`·`bitbudget`의 `hNJ`, `cut`의 `hn`, `bitbudget`의 `hK`,
    `dyadic_stay`의 두 개), 큰 거듭제곱은 지수 명시(`pow2_mono (a := …) (b := …)`)나 추상화 보조정리로
    처리하고, `base_mid`·`base_1024`·`special`에만 `exponentiation.threshold`를 국소적으로 올림.
  - 공리: `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]`. `Lean.ofReduceBool`은
    `native_decide` 유한 검사(carry, early, inv, short, cap 16·17, rev 표 5개, fwd 표 14개, base)에서 옴.
  - 커널 `decide` 측정(비트 연산 s₂, 초당 약 3천 번): early·inv·short·base(33만 번)는 가능권,
    cap(350만), fwd 표(400만 걸음 × 65), rev 1028(2,700만 칸), carry(1.5억)는 직접 계산 불가.
    다음 목표: 증명을 발전시켜 큰 유한 검사 의존을 줄이기 (해석적 대체, 도달 상태만 담은 인증서).

- 2026-12-20 7: round 3로 교체. 후보 증명 체인의 native_decide 전부 제거.
  - §§3–4 `DRBarrier`: 식 (1), 장벽 보조정리, R₀(17) ≤ 24, R₀(36) ≤ 61, R₀(132) ≤ 157,
    R₁(17) ≤ 2048, R₁(132) ≤ 2^34, R₂(132) ≤ 2^112, `rev_mid`. 작은 사실은 `DRKernel`의
    연료형 s₂/G를 커널이 계산 (`decide +kernel`, 공리 추가 없음).
  - §6 `DRCarry`: 식 gap을 k ≥ 9 전부에서 단일 상계로 (`carry_gap`), carry 표 삭제.
  - §7 `DRShort`: k ≤ 8 짧은 자리올림을 손으로 (`short_small`), 우선 규칙 문턱 32 → 9,
    예외 역상은 창 [52, 74]만 계산 (`inv_table`), early는 21개 짧은 궤도를 커널 계산.
  - §5 `DRFwd`: Z₃₆ ≤ 68, Z₁₆ ≤ 36 (중간 장벽), p = 2..15의 보조정리 3 (fwd 표 14개 삭제).
  - §8 `DRMid`: k = 11..14 불변성 v_{P+M} ≤ P+13 (4단계 블록, `blkOk` 검사는 시작값만),
    k ≥ 15 귀납 (`mid_gen`: 15..38은 Z₃₆, 39..62는 바닥 64·지수 29, 그 위는 `asc_fwd`),
    `cap_of`를 m ≥ 12로, `cap_4096` (v_B ≤ 2061). cap 16·17 표 삭제.
  - §9: 하강 창에서 시계 최상위 비트 ≥ k인 구간을 계수 0으로 비교 (`rev_top`), `special0`
    (R₀(k) ≤ 1.8k, R₀(2k) ≤ 12k; r = 0은 R₁(17), r = 1은 `rev_mid`, 이후 `revlem_large`).
  - §13: 5절은 r ≥ 2에서만 사용 (`common_point (q+2)`), `special`은 `revlem_large`만.
  - 탑 K₀ = 4096. 바닥 P₀(4096) (`DRBase`): t = 2K까지 하한 −K/2와 `rev_top` + R₀(17) ≤ 24로
    상태가 [−2048, 4120]에 들어가고, 그 뒤 8192걸음은 상태 집합 전파를 커널이 검사
    (`tools/gen_base.py`가 만든 `DRBaseProp`, 50개 검사, 빌드 약 7분; 끝값 4130).
    round 3 §§10–11의 손 논증(두 구간, 압축, 시계 1930의 다섯 번 합류) 대신 이 계산을 씀.
  - 삭제: `DRTables`, `DRDiagChecks`, 표 검사기(`TableSpec`, `checkRev`, `fwdOk`, carry/early/
    inv/short/cap 검사기), P₀(1024) 기초 계산. `check.sh`는 CheckCand 오류도 실패로 보고.
  - 남은 native_decide: 후보 증명이 쓰지 않는 옛 모듈 `DRCert`, `DRLap`뿐.
- 2026-12-20 8: 바닥 P₀(4096)의 상태 집합 전파(50개 커널 검사, 빌드 7분)를 round 3 §§10–11 논증으로 교체
  (`DRBaseHand.lean`). 생성기 `tools/gen_base.py`와 `DRBaseKernel/Prop/Sound/Chain` 삭제.
  - 좌표 V = K−1−y. 비용 13−s(n)인 두 구간(t = 3K−n, 2K−n)에서 안쪽은 식 diag, 음수는 곧바로
    V ≤ 27로 재진입, K 위 초과는 z' = F(z)−12+s(n). §9의 z ≤ 24는 시계 2^11 이상에서 `rev_top`으로.
  - `IntA.late`: 시각 264 이후 V ≤ 30 재진입은 포락선(512까지 바닥 30, 이후 Z₃₆) 아래, 끝에서 36.
  - `IntA.first`: 끝에서 y = −1 또는 V ≤ 2061 (뒤 절반 내내 안쪽이면 `cap_4096`).
  - `IntA.second`: 끝에서 y = −1 또는 V ≤ 36. 시작 체크포인트에서 보조정리 4로 상단 이탈,
    이탈이 264 이후임을 직선 상계(2061부터 264걸음)·증가량 13·K 위 25개 궤도로 보임.
  - `IntB.final`: t = K−n(비용 12−s(n))에서 두 상계 (W, Z)가 시계 1930에 (4, 5)로 압축,
    round 3 `Fold.lean`의 합류 항등식(`R3.at1930`, 이식)으로 t = 2161에서 y = 4097.
  - 커널 계산은 짧은 상계 수열뿐: 포락선 248걸음, 직선 264걸음, 궤도 25개 × 264걸음, (W, Z) 1934걸음.
    round 3는 이것들도 손으로 셈 (예: 압축 구간의 누적 감소 −64). 전체 빌드에서 바닥 부분은 1분 남짓.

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
