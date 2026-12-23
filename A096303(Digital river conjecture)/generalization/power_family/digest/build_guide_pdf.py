# -*- coding: utf-8 -*-
"""Build generalization/power_family/digest/PowerFamily_guide.pdf — a friendly,
insight-driven Korean reading guide to DigitalRiversOneAboveAPowerOfTwo.tex,
with 10 Python-computed SVG diagrams, KaTeX math, and Chrome headless PDF rendering.
"""
from __future__ import annotations

import html
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "_build"
BUILD.mkdir(exist_ok=True)
HTML_OUT = BUILD / "PowerFamily_guide.html"
PDF_OUT = ROOT / "PowerFamily_guide.pdf"
CHROME = Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe")

# Palette matching DigitalRiversOneAboveAPowerOfTwo.tex
TEAL = "#00695E"
TEAL_LIGHT = "#E6F2F0"
INK = "#173957"
INK_LIGHT = "#EEF3F7"
MUTED = "#486478"
AMBER = "#B45309"
AMBER_LIGHT = "#FEF3E2"
ROSE = "#9F1239"
ROSE_LIGHT = "#FCEEF2"
SLATE = "#334155"
BORDER = "#CBD5E1"
BG = "#F8FAFC"


# ---------------------------------------------------------------------------
# Exact base-b arithmetic helpers
# ---------------------------------------------------------------------------
def sb(b: int, n: int) -> int:
    ans = 0
    while n:
        n, r = divmod(n, b)
        ans += r
    return ans


def Fb(b: int, n: int) -> int:
    return n + sb(b, n)


def dstep(b: int, i: int, v: int) -> int:
    return Fb(b, v) + 1 - sb(b, i)


def svg_wrap(w: int, h: int, inner: str, caption: str = "", label: str = "") -> str:
    cap_html = ""
    if caption:
        lbl = f'<span class="fig-lbl">{html.escape(label)}</span> ' if label else ""
        cap_html = f"<figcaption>{lbl}{caption}</figcaption>"
    return (
        f'<figure class="fig">'
        f'<svg viewBox="0 0 {w} {h}" width="100%" xmlns="http://www.w3.org/2000/svg" '
        f'style="max-width:{w}px;height:auto;display:block;margin:0 auto;">'
        f"{inner}</svg>{cap_html}</figure>"
    )


# ---------------------------------------------------------------------------
# SVG 0.3: Base-17 F non-monotonicity vs mod-16 phase monotonicity
# ---------------------------------------------------------------------------
def svg_phase_mono() -> str:
    b, D = 17, 16
    w, h = 720, 212
    parts = []
    pad_l, pad_r, pad_t, pad_b = 48, 22, 26, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    xmin, xmax = 0, 52
    ymin, ymax = 0, 96

    def xx(x: int) -> float: return pad_l + (x - xmin) * pw / (xmax - xmin)
    def yy(y: float) -> float: return pad_t + ph - (y - ymin) * ph / (ymax - ymin)

    for yv in (0, 20, 40, 60, 80):
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv):.1f}" x2="{pad_l+pw}" y2="{yy(yv):.1f}" stroke="#E2E8F0" stroke-width="0.7"/>')
        parts.append(f'<text x="{pad_l-6}" y="{yy(yv)+3:.1f}" text-anchor="end" font-size="8" fill="{MUTED}">{yv}</text>')
    for p in (17, 34, 51):
        parts.append(f'<line x1="{xx(p):.1f}" y1="{pad_t}" x2="{xx(p):.1f}" y2="{pad_t+ph}" stroke="{ROSE}" stroke-width="0.85" stroke-dasharray="3 3" opacity="0.65"/>')
        parts.append(f'<text x="{xx(p):.1f}" y="{pad_t-6}" text-anchor="middle" font-size="7.8" fill="{ROSE}">{p//17}·17={p}</text>')

    # Raw F curve
    fpts = " ".join(f"{xx(x):.1f},{yy(Fb(b, x)):.1f}" for x in range(xmin, xmax + 1))
    parts.append(f'<polyline points="{fpts}" fill="none" stroke="#94A3B8" stroke-width="1.2"/>')
    # Highlight drops at 16->17 and 33->34
    for x in (16, 33, 50):
        parts.append(f'<line x1="{xx(x):.1f}" y1="{yy(Fb(b,x)):.1f}" x2="{xx(x+1):.1f}" y2="{yy(Fb(b,x+1)):.1f}" stroke="{ROSE}" stroke-width="2.1"/>')

    # Residue classes mod 16: r=0 (teal) and r=5 (amber)
    for r, col, name in [(0, TEAL, "x ≡ 0 (mod 16)"), (5, AMBER, "x ≡ 5 (mod 16)")]:
        pts = [(x, Fb(b, x)) for x in range(r, xmax + 1, D)]
        poly = " ".join(f"{xx(x):.1f},{yy(y):.1f}" for x, y in pts)
        parts.append(f'<polyline points="{poly}" fill="none" stroke="{col}" stroke-width="2.2"/>')
        for x, y in pts:
            parts.append(f'<circle cx="{xx(x):.1f}" cy="{yy(y):.1f}" r="3.6" fill="{col}" stroke="#FFFFFF" stroke-width="1"/>')
            parts.append(f'<text x="{xx(x):.1f}" y="{yy(y)-7:.1f}" text-anchor="middle" font-size="7.4" font-weight="700" fill="{col}">{y}</text>')

    for x in range(0, xmax + 1, 8):
        parts.append(f'<text x="{xx(x):.1f}" y="{pad_t+ph+13}" text-anchor="middle" font-size="7.8" fill="{MUTED}">{x}</text>')
    parts.append(f'<text x="{xx(17)+4}" y="{yy(18)+10}" font-size="7.4" font-weight="700" fill="{ROSE}">F(16)=32 &gt; F(17)=18</text>')
    # Legend
    parts.append(f'<rect x="525" y="136" width="166" height="44" rx="4" fill="#FFFFFF" stroke="{BORDER}" stroke-width="0.7"/>')
    parts.append(f'<line x1="533" y1="149" x2="553" y2="149" stroke="{TEAL}" stroke-width="2.2"/><text x="558" y="152" font-size="7.8" fill="{TEAL}">법 16 나머지 0 (단조 상승)</text>')
    parts.append(f'<line x1="533" y1="163" x2="553" y2="163" stroke="{AMBER}" stroke-width="2.2"/><text x="558" y="166" font-size="7.8" fill="{AMBER}">법 16 나머지 5 (단조 상승)</text>')
    parts.append(f'<line x1="533" y1="175" x2="553" y2="175" stroke="{ROSE}" stroke-width="1.8"/><text x="558" y="178" font-size="7.4" fill="{ROSE}">17의 배수 경계 급락</text>')
    return svg_wrap(w, h, "\n".join(parts), "17진법에서 F(x) = x + s₁₇(x)는 17의 배수마다 최대 16씩 급락하지만(회색·붉은 선), 법 D = 16 나머지가 같은 점끼리만 이으면(청록·주황) b³ = 4913 미만에서 절대 감소하지 않는다.", "그림 0.3.")


# ---------------------------------------------------------------------------
# SVG 0.5: Base-17 diagonal orbit landing on the diagonal v_i = i
# ---------------------------------------------------------------------------
def svg_b17_diag() -> str:
    b = 17
    w, h = 720, 186
    pad_l, pad_r, pad_t, pad_b = 48, 24, 24, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    i0, i1 = 272, 280
    def xx(i: int) -> float: return pad_l + (i - i0) * pw / (i1 - i0)
    def yy(d: float) -> float: return pad_t + ph - (d + 4) * ph / 42

    parts = [
        f'<line x1="{pad_l}" y1="{yy(0):.1f}" x2="{pad_l+pw}" y2="{yy(0):.1f}" stroke="{TEAL}" stroke-width="1.3" stroke-dasharray="4 3"/>',
        f'<text x="{pad_l+pw-4}" y="{yy(0)-5:.1f}" text-anchor="end" font-size="7.8" font-weight="700" fill="{TEAL}">대각선 v_i = i (높이 0)</text>',
    ]
    for dv in (0, 16, 32):
        parts.append(f'<line x1="{pad_l}" y1="{yy(dv):.1f}" x2="{pad_l+pw}" y2="{yy(dv):.1f}" stroke="#E2E8F0" stroke-width="0.7"/>')
        parts.append(f'<text x="{pad_l-7}" y="{yy(dv)+3:.1f}" text-anchor="end" font-size="8" fill="{MUTED}">+{dv}</text>')

    pts = []
    v = 288
    for i in range(i0, i1 + 1):
        pts.append((i, v, v - i, sb(b, v), sb(b, i)))
        v = dstep(b, i, v)

    poly = " ".join(f"{xx(i):.1f},{yy(d):.1f}" for i, _, d, _, _ in pts)
    parts.append(f'<polyline points="{poly}" fill="none" stroke="{INK}" stroke-width="2.1"/>')
    for i, vv, d, sv, si in pts:
        col = TEAL if d == 0 else (AMBER if vv >= 289 else INK)
        parts.append(f'<circle cx="{xx(i):.1f}" cy="{yy(d):.1f}" r="4.0" fill="{col}" stroke="#FFFFFF" stroke-width="1.1"/>')
        dy = -9 if i not in (274,) else -11
        anchor = "start" if i == i0 else ("end" if i == i1 else "middle")
        parts.append(f'<text x="{xx(i):.1f}" y="{yy(d)+dy:.1f}" text-anchor="{anchor}" font-size="7.8" font-weight="700" fill="{col}">v={vv}</text>')
        parts.append(f'<text x="{xx(i):.1f}" y="{pad_t+ph+13}" text-anchor="middle" font-size="8" fill="{MUTED}">i={i}</text>')
        parts.append(f'<text x="{xx(i):.1f}" y="{pad_t+ph+25}" text-anchor="middle" font-size="7.1" fill="{SLATE}">s={sv}−{si}</text>')

    parts.append(f'<text x="{xx(274)}" y="{yy(32)+16}" text-anchor="middle" font-size="7.5" fill="{AMBER}">306 = 1·17²+17 → s=2 급락!</text>')
    parts.append(f'<text x="{xx(276)}" y="{yy(0)+15}" text-anchor="middle" font-size="7.6" font-weight="700" fill="{TEAL}">대각선 착지 → 영구 고정</text>')
    return svg_wrap(w, h, "\n".join(parts), "17진법 대각선 재귀 (diag)의 실제 궤도((272, 288) 출발, Python 계산). v가 17² = 289를 먼저 넘어 자릿수 합이 2로 떨어지자, i = 276에서 정확히 v_i = i에 착지한다.", "그림 0.5.")


# ---------------------------------------------------------------------------
# SVG 1: Full proof architecture roadmap
# ---------------------------------------------------------------------------
def svg_architecture() -> str:
    w, h = 720, 250
    boxes = [
        (12, 16, 134, 58, "§1 위상 정렬·기초", "불일치 2배 (mod D)\n< b³ 단조 비감소", TEAL_LIGHT, TEAL),
        (12, 98, 134, 58, "§2 순방향 비교", "4자리 장벽 U\n4M 수축 → H₁ / H*", INK_LIGHT, INK),
        (12, 178, 134, 58, "§3 역순 비교", "정렬 2자리 M+13D\nR_{2D} ≤ b^{X/20D}", INK_LIGHT, INK),
        (184, 24, 148, 56, "§4 복귀·엄밀 지연", "check (예외 없음!)\ncap: 1 − 1/(2b)", INK_LIGHT, INK),
        (184, 102, 148, 56, "§5 고정 피벗 Δ", "P = b^{p*}, 4블록 이득\n17진법: 48641 > 46835", AMBER_LIGHT, AMBER),
        (184, 180, 148, 56, "§6 짧은 단어 seed", "k₀=D/4+3 몫 점화식\n3값 → 2값 → 1값", TEAL_LIGHT, TEAL),
        (372, 46, 152, 64, "§7 두 중간 강하", "k₀ → k₁ → k₂\n(b^{k_i}−1)/D\n단일-구간 축소", AMBER_LIGHT, AMBER),
        (372, 140, 152, 64, "§8 고차 두-구간 강하", "k_{i+1} = b^{k_i}\nP₀(Dk_i−1) &\nP₁(Db^{k_i})", TEAL_LIGHT, TEAL),
        (560, 44, 146, 72, "§9 세 구간 임베딩", "(c+D−1, c, c+1)\n띠 → P₁(Dh)\n정리 1 완결", "#DCEEEA", TEAL),
        (560, 144, 146, 62, "§§10–11 분류·한계", "2,3,5,9 결합 → 전체 분류\nO(X loglog X/(log X)^{1/D})", "#F1F5F9", MUTED),
    ]
    arrows = [
        (79, 74, 79, 98, TEAL),
        (146, 127, 184, 127, MUTED),
        (146, 207, 184, 58, MUTED),
        (146, 127, 184, 52, MUTED),
        (258, 80, 258, 102, MUTED),
        (332, 130, 372, 82, AMBER),
        (332, 52, 372, 70, MUTED),
        (332, 208, 372, 96, TEAL),
        (448, 110, 448, 140, TEAL),
        (332, 62, 372, 160, MUTED),
        (524, 172, 560, 88, TEAL),
        (633, 116, 633, 144, MUTED),
        (146, 207, 372, 182, MUTED),
    ]
    parts = [
        "<defs>",
        f'<marker id="pf-m" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L9,5 L0,9 z" fill="{MUTED}"/></marker>',
        f'<marker id="pf-t" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L9,5 L0,9 z" fill="{TEAL}"/></marker>',
        f'<marker id="pf-a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L9,5 L0,9 z" fill="{AMBER}"/></marker>',
        "</defs>",
    ]
    for x1, y1, x2, y2, col in arrows:
        mk = "pf-t" if col == TEAL else ("pf-a" if col == AMBER else "pf-m")
        parts.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{col}" stroke-width="1.4" opacity="0.75" marker-end="url(#{mk})"/>')
    for x, y, bw, bh, title, sub, fill, stroke in boxes:
        parts.append(f'<rect x="{x}" y="{y}" width="{bw}" height="{bh}" rx="6" fill="{fill}" stroke="{stroke}" stroke-width="1.35"/>')
        parts.append(f'<text x="{x+bw/2}" y="{y+18}" text-anchor="middle" font-size="9.9" font-weight="700" fill="{INK}">{title}</text>')
        for li, line in enumerate(sub.split("\n")):
            parts.append(f'<text x="{x+bw/2}" y="{y+32+li*12.5}" text-anchor="middle" font-size="8.0" fill="{SLATE}">{line}</text>')
    return svg_wrap(w, h, "\n".join(parts), "DigitalRiversOneAboveAPowerOfTwo.tex 전체 의존 구조. 위상 정렬이 예외 없는 check와 4자리 장벽을 주고, 두 번의 중간 강하(§7)가 §6의 짧은 단어와 §8의 무한 지수탑을 잇는다.", "그림 1.")


# ---------------------------------------------------------------------------
# SVG 2: Three-interval embedding (c+D-1, c, c+1)
# ---------------------------------------------------------------------------
def svg_three_intervals() -> str:
    w, h = 720, 178
    parts = [
        "<defs>",
        f'<marker id="t-ar" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0,1 L9,5 L0,9 z" fill="{TEAL}"/></marker>',
        "</defs>",
        f'<rect x="16" y="48" width="90" height="68" rx="5" fill="#F1F5F9" stroke="{MUTED}" stroke-width="1.2"/>',
        f'<text x="61" y="78" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">[0, DA²]</text>',
        f'<text x="61" y="94" text-anchor="middle" font-size="7.8" fill="{MUTED}">출발점 (T_d)</text>',
        f'<rect x="132" y="38" width="150" height="88" rx="5" fill="{AMBER_LIGHT}" stroke="{AMBER}" stroke-width="1.4"/>',
        f'<text x="207" y="58" text-anchor="middle" font-size="9.4" font-weight="700" fill="{AMBER}">구간 1 (접두 D)</text>',
        f'<text x="207" y="75" text-anchor="middle" font-size="8.3" fill="{INK}">이동항 c + D − 1</text>',
        f'<text x="207" y="92" text-anchor="middle" font-size="7.8" fill="{SLATE}">보조정리 trans</text>',
        f'<text x="207" y="109" text-anchor="middle" font-size="7.7" fill="{MUTED}">y_A ≥ Q−1−H⁴ or 작음</text>',
        f'<rect x="300" y="38" width="146" height="88" rx="5" fill="{INK_LIGHT}" stroke="{INK}" stroke-width="1.4"/>',
        f'<text x="373" y="58" text-anchor="middle" font-size="9.4" font-weight="700" fill="{INK}">구간 2 (접두 b)</text>',
        f'<text x="373" y="75" text-anchor="middle" font-size="8.3" fill="{SLATE}">이동항 c (ε = 0)</text>',
        f'<text x="373" y="92" text-anchor="middle" font-size="7.8" fill="{MUTED}">check → 늦은 재표기</text>',
        f'<text x="373" y="109" text-anchor="middle" font-size="7.7" fill="{INK}">모든 궤도 띠로 압축</text>',
        f'<rect x="452" y="54" width="22" height="56" rx="3" fill="{AMBER_LIGHT}" stroke="{AMBER}" stroke-width="1.3"/>',
        f'<text x="463" y="45" text-anchor="middle" font-size="7.6" font-weight="700" fill="{AMBER}">띠</text>',
        f'<text x="463" y="124" text-anchor="middle" font-size="6.9" fill="{AMBER}">[-H⁴−1, Dh+h/2]</text>',
        f'<rect x="480" y="38" width="156" height="88" rx="5" fill="{TEAL_LIGHT}" stroke="{TEAL}" stroke-width="1.6"/>',
        f'<text x="558" y="58" text-anchor="middle" font-size="9.4" font-weight="700" fill="{TEAL}">구간 3 (접두 b+1)</text>',
        f'<text x="558" y="75" text-anchor="middle" font-size="8.3" fill="{INK}">이동항 c + 1 (ε = 1)</text>',
        f'<text x="558" y="92" text-anchor="middle" font-size="7.9" fill="{SLATE}">정확히 (signed)</text>',
        f'<text x="558" y="109" text-anchor="middle" font-size="8.0" font-weight="700" fill="{TEAL}">K = Dh, e = 1 ⇒ P₁(Dh)</text>',
        f'<circle cx="680" cy="82" r="14" fill="{TEAL}"/>',
        f'<text x="680" y="86" text-anchor="middle" font-size="10.2" font-weight="700" fill="#FFFFFF">p*</text>',
        f'<text x="680" y="110" text-anchor="middle" font-size="7.6" fill="{TEAL}">단일 공통점</text>',
        f'<line x1="106" y1="82" x2="130" y2="82" stroke="{TEAL}" stroke-width="1.6" marker-end="url(#t-ar)"/>',
        f'<line x1="282" y1="82" x2="298" y2="82" stroke="{TEAL}" stroke-width="1.6" marker-end="url(#t-ar)"/>',
        f'<line x1="446" y1="82" x2="452" y2="82" stroke="{TEAL}" stroke-width="1.5"/>',
        f'<line x1="474" y1="82" x2="480" y2="82" stroke="{TEAL}" stroke-width="1.5"/>',
        f'<line x1="636" y1="82" x2="665" y2="82" stroke="{TEAL}" stroke-width="1.7" marker-end="url(#t-ar)"/>',
        f'<text x="360" y="158" text-anchor="middle" font-size="7.9" fill="{INK}">h = b^{{k_i}} (i ≥ 3),  A = b^h,  Q = A/b,  c = A − Dh − 1,  d = c − 1,  구간 위치: DA², bA², (b+1)A² .. (b+3)A²</text>',
    ]
    return svg_wrap(w, h, "\n".join(parts), "§9의 세 연속 구간 임베딩. 2진법의 (c, c, c+1)과 달리 앞자리가 D, b, b+1이라 이동항이 (c+D−1, c, c+1)이며, 구간 1에서 trans가 같은 역할을 해 준다.", "그림 2.")


# ---------------------------------------------------------------------------
# SVG 3: Base-17 aligned forward envelope (Lemma bar & smallf)
# ---------------------------------------------------------------------------
def svg_b17_forward() -> str:
    b, D = 17, 16
    M, B, V, U = b * b, b ** 3, b ** 3 + b * b, b ** 3 + b * b + b
    H1 = (2 * (D // 4 + 3) + 2) * D  # 256
    N = b ** 4  # 83521

    sarr = [0] * (N + 1)
    for i in range(1, N + 1):
        sarr[i] = sarr[i // b] + (i % b)
    maxf = [0] * (U + 20)
    for x in range(len(maxf)):
        maxf[x] = max(x + sarr[x], maxf[x - D] if x >= D else 0)

    upper = H1
    pts = [(0, upper)]
    peak = upper
    step_sample = 500
    for i in range(N):
        x = upper - ((upper - i - 1) % D)
        upper = max(H1, maxf[x] - sarr[i]) if x >= 0 else H1
        if upper > peak:
            peak = upper
        if (i + 1) % step_sample == 0 or i + 1 in (B - M, B, V, 2 * B, N - 4 * M, N):
            pts.append((i + 1, upper))

    w, h = 720, 200
    pad_l, pad_r, pad_t, pad_b = 54, 22, 24, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    def xx(i: int) -> float: return pad_l + i * pw / N
    def yy(y: float) -> float: return pad_t + ph - y * ph / 5600

    parts = [
        f'<rect x="{xx(N-4*M):.1f}" y="{pad_t}" width="{xx(N)-xx(N-4*M):.1f}" height="{ph}" fill="{TEAL_LIGHT}" opacity="0.8"/>',
        f'<text x="{xx(N-2*M):.1f}" y="{pad_t+12}" text-anchor="middle" font-size="7.1" font-weight="700" fill="{TEAL}">4M</text>',
    ]
    for yv, col, lbl in [(H1, TEAL, f"H₁={H1}"), (B, MUTED, f"B={B}"), (U, ROSE, f"U={U}")]:
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv):.1f}" x2="{pad_l+pw}" y2="{yy(yv):.1f}" stroke="{col}" stroke-width="0.95" stroke-dasharray="3 3"/>')
        parts.append(f'<text x="{pad_l-6}" y="{yy(yv)+3:.1f}" text-anchor="end" font-size="7.8" fill="{col}">{yv}</text>')
        if yv == U:
            parts.append(f'<text x="{pad_l+8}" y="{yy(yv)-4:.1f}" font-size="7.5" fill="{col}">{lbl} (실측 피크 {peak})</text>')

    for xv, lbl in [(B, "B"), (2 * B, "2B"), (N, "b⁴=83521")]:
        parts.append(f'<line x1="{xx(xv):.1f}" y1="{pad_t}" x2="{xx(xv):.1f}" y2="{pad_t+ph}" stroke="#E2E8F0" stroke-width="0.8"/>')
        parts.append(f'<text x="{xx(xv):.1f}" y="{pad_t+ph+13}" text-anchor="middle" font-size="7.6" fill="{MUTED}">{lbl}</text>')
    parts.append(f'<text x="{pad_l}" y="{pad_t+ph+13}" text-anchor="middle" font-size="7.6" fill="{MUTED}">0</text>')

    poly = " ".join(f"{xx(i):.1f},{yy(v):.1f}" for i, v in pts)
    parts.append(f'<polyline points="{poly}" fill="none" stroke="{INK}" stroke-width="1.35"/>')
    parts.append(f'<circle cx="{xx(N):.1f}" cy="{yy(upper):.1f}" r="3.4" fill="{TEAL}"/>')
    parts.append(f'<text x="{xx(N)-6}" y="{yy(upper)-8}" text-anchor="end" font-size="7.8" font-weight="700" fill="{TEAL}">끝점 {upper} = H₁</text>')
    return svg_wrap(w, h, "\n".join(parts), "17진법 정렬 순방향 비교 포락선(i = 0 → b⁴ = 83,521, 바닥 H₁ = 256, Python 전수 계산). 4자리 장벽 U = 5,219를 끝까지 지키며, 마지막 4M 스텝에서 정확히 256으로 복귀한다.", "그림 3.")


# ---------------------------------------------------------------------------
# SVG 4: Base-17 aligned reverse barrier A_1(M) <= M + 13D
# ---------------------------------------------------------------------------
def svg_b17_reverse() -> str:
    b, D = 17, 16
    M = b * b
    w, h = 720, 174
    # Show the exact 3 consecutive low blocks l=0,1,2 counter escalation 1 -> 3 -> 6 -> 13
    parts = [
        f'<text x="360" y="20" text-anchor="middle" font-size="9.8" font-weight="700" fill="{INK}">§3 정렬 역순 비교의 "낮은 블록" 3연속 카운터 w 팽창과 회복 (A₁(M) ≤ M + 13D)</text>',
    ]
    blocks = [
        (36, 152, "낮은 블록 1 (l = 0)", "w: 1 → 3", "끝 ≤ 3D − 2", INK_LIGHT, INK, 28),
        (206, 152, "낮은 블록 2 (l = 1)", "w: 2 → 6", "끝 ≤ 6D − 3", AMBER_LIGHT, AMBER, 54),
        (376, 152, "낮은 블록 3 (l = 2)", "w: 5 → 13", "피크 ≤ 13D", ROSE_LIGHT, ROSE, 102),
        (546, 138, "다음 블록 (s(q) ≥ D)", "13스텝 내 복귀", "z ≤ D − 1", TEAL_LIGHT, TEAL, 20),
    ]
    for x, bw, title, mid, bot, fill, stroke, barh in blocks:
        by = 148 - barh
        parts.append(f'<rect x="{x}" y="{by}" width="{bw}" height="{barh}" rx="5" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>')
        parts.append(f'<text x="{x+bw/2}" y="164" text-anchor="middle" font-size="7.8" font-weight="700" fill="{stroke}">{title}</text>')
        parts.append(f'<text x="{x+bw/2}" y="{by-16}" text-anchor="middle" font-size="8.2" font-weight="700" fill="{INK}">{mid}</text>')
        parts.append(f'<text x="{x+bw/2}" y="{by-4}" text-anchor="middle" font-size="7.6" fill="{SLATE}">{bot}</text>')
    # Arrows between bars
    for ax in (188, 358, 528):
        parts.append(f'<line x1="{ax+2}" y1="110" x2="{ax+16}" y2="110" stroke="{MUTED}" stroke-width="1.5"/>')
        parts.append(f'<polygon points="{ax+16},110 {ax+11},106.5 {ax+11},113.5" fill="{MUTED}"/>')
    # Reference line D-1
    parts.append(f'<line x1="28" y1="128" x2="692" y2="128" stroke="{TEAL}" stroke-width="1" stroke-dasharray="4 3"/>')
    parts.append(f'<text x="28" y="124" font-size="7.2" fill="{TEAL}">기본 장벽 z = D − 1</text>')
    return svg_wrap(w, h, "\n".join(parts), "보조정리 arev: 계수 c ≤ 1일 때 연속된 낮은 블록은 최대 3개(l = 0, 1, 2)뿐이며, 카운터 w는 2w₀+l+1 규칙으로 3 → 6 → 13까지만 커진 뒤 다음 높은 블록 13스텝 안에 D−1 이하로 돌아온다.", "그림 4.")


# ---------------------------------------------------------------------------
# SVG 5: Base-17 terminal gap (48,641 > 46,835 = Delta)
# ---------------------------------------------------------------------------
def svg_b17_gap() -> str:
    b, D = 17, 16
    M, B, p = b * b, b ** 3, D // 4 + 6
    L = 2 * b + 5
    delta = (D * (p - 1) + 1) * (M + 2 * b)

    floor = -L
    vals = [(0, floor)]
    idx = 0
    for q in (3, 2, 1, 0):
        for e in reversed(range(b)):
            idx += 1
            a, z0 = divmod(floor + L, B)
            z = z0 - L
            prefix = max(0, z // M)
            j = 6 - q - e + a
            if j + prefix < 0:
                floor = a * B - L
            else:
                gain = 143 + 288 * (j + prefix)
                floor = min((a + 1) * B - L, floor + gain)
            vals.append((idx, floor))

    w, h = 720, 200
    pad_l, pad_r, pad_t, pad_b = 56, 24, 24, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    def xx(i: int) -> float: return pad_l + i * pw / 68
    def yy(y: float) -> float: return pad_t + ph - (y + 2000) * ph / 54000

    parts = []
    for k, lbl in [(17, "q=3 끝 (3,989)"), (34, "q=2 끝 (11,658)"), (51, "q=1 끝 (22,348)"), (68, "q=0 끝 (48,641)")]:
        parts.append(f'<line x1="{xx(k):.1f}" y1="{pad_t}" x2="{xx(k):.1f}" y2="{pad_t+ph}" stroke="#E2E8F0" stroke-width="0.9"/>')
        parts.append(f'<text x="{xx(k)-2:.1f}" y="{pad_t+ph+13}" text-anchor="end" font-size="7.3" fill="{MUTED}">{lbl}</text>')
    for yv in (0, 20000, 40000):
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv):.1f}" x2="{pad_l+pw}" y2="{yy(yv):.1f}" stroke="#F1F5F9" stroke-width="0.8"/>')
        parts.append(f'<text x="{pad_l-6}" y="{yy(yv)+3:.1f}" text-anchor="end" font-size="7.8" fill="{MUTED}">{yv:,}</text>')

    parts.append(f'<line x1="{pad_l}" y1="{yy(delta):.1f}" x2="{pad_l+pw}" y2="{yy(delta):.1f}" stroke="{ROSE}" stroke-width="1.3" stroke-dasharray="4 3"/>')
    parts.append(f'<text x="{pad_l+8}" y="{yy(delta)-4:.1f}" font-size="8" font-weight="700" fill="{ROSE}">목표 간격 Δ = {delta:,}</text>')

    poly = " ".join(f"{xx(i):.1f},{yy(v):.1f}" for i, v in vals)
    parts.append(f'<polyline points="{poly}" fill="none" stroke="{TEAL}" stroke-width="2.2"/>')
    for idx_m, col in [(17, INK), (34, INK), (51, AMBER), (68, TEAL)]:
        v = vals[idx_m][1]
        parts.append(f'<circle cx="{xx(idx_m):.1f}" cy="{yy(v):.1f}" r="3.8" fill="{col}" stroke="#FFFFFF" stroke-width="1"/>')
    parts.append(f'<text x="{xx(68)-5}" y="{yy(48641)-8}" text-anchor="end" font-size="8.0" font-weight="700" fill="{TEAL}">48,641 &gt; 46,835 (+1,806 여유!)</text>')
    return svg_wrap(w, h, "\n".join(parts), "17진법(D = 16) 끝점 간격 보조정리 gap의 68개 그룹(4개 블록 × 17개 M-그룹) 누적 하한(Python 계산, verify.py와 일치). 표 없이 순수 부등식으로 Δ = 46,835를 넘긴다.", "그림 5.")


# ---------------------------------------------------------------------------
# SVG 6: Base-17 initial synchronizing word (Lemma seed) quotient collapse
# ---------------------------------------------------------------------------
def svg_b17_seed() -> str:
    b, D, k = 17, 16, 7
    K = D * k - 1
    T = (D * b + 1) * b  # 4641
    # Trace exact quotients from r=15 down to 0
    ys = {D * v + (D - 1) for v in range(-3, k + 1)}  # v in -3..7
    layers = []
    for r in range(D - 1, -1, -1):
        t = T - (D - 1 - r)
        qs = sorted((y - r) // D for y in ys)
        layers.append((r, qs))
        ys = {y + (sb(b, y) if y >= 0 else K - sb(b, -1 - y)) - sb(b, t - 1) for y in ys}

    w, h = 720, 206
    xs = [36 + i * 38.5 for i in range(16)] + [664, 698]
    def yy(v: int) -> float: return 36 + (7 - v) * 12.2

    parts = [
        f'<text x="360" y="18" text-anchor="middle" font-size="9.5" font-weight="700" fill="{INK}">§6 17진법(k₀ = 7, K = 111) 초기 단어 seed — 몫 v ∈ [−3, 7]이 18스텝 만에 값 62로 합류</text>',
    ]
    for v in range(-3, 8):
        parts.append(f'<line x1="32" y1="{yy(v):.1f}" x2="{xs[15]:.1f}" y2="{yy(v):.1f}" stroke="#F1F5F9" stroke-width="0.65"/>')
        if v in (-3, -1, 0, 4, 7):
            parts.append(f'<text x="24" y="{yy(v)+2.8:.1f}" text-anchor="end" font-size="7.4" fill="{MUTED}">{v}</text>')

    # Draw quotient dots & count labels
    for i, (r, qs) in enumerate(layers):
        parts.append(f'<text x="{xs[i]:.1f}" y="186" text-anchor="middle" font-size="7.0" fill="{MUTED}">r={r}</text>')
        parts.append(f'<text x="{xs[i]:.1f}" y="198" text-anchor="middle" font-size="6.8" fill="{TEAL if len(qs)<=3 else MUTED}">({len(qs)})</text>')
        for v in qs:
            col = ROSE if v == -1 else (TEAL if (r == 0 and v in (-1, 0, 4)) else INK)
            rad = 3.2 if r in (15, 0) else 2.5
            parts.append(f'<circle cx="{xs[i]:.1f}" cy="{yy(v):.1f}" r="{rad}" fill="{col}"/>')
        if i < len(layers) - 1:
            r_next = layers[i + 1][0]
            for v in qs:
                nv = (v - 1 + (1 if v > r else 0)) if v >= 0 else (v + k - 2 - (1 if (-v + r > D) else 0))
                parts.append(f'<line x1="{xs[i]:.1f}" y1="{yy(v):.1f}" x2="{xs[i+1]:.1f}" y2="{yy(nv):.1f}" stroke="#94A3B8" stroke-width="0.8" opacity="0.65"/>')

    # Final two steps: cost D+1 -> {-17, 63}, cost D -> {62}
    for v in (-1, 0, 4):
        target_y = yy(-1) if v == 0 else yy(4)
        parts.append(f'<line x1="{xs[15]:.1f}" y1="{yy(v):.1f}" x2="{xs[16]:.1f}" y2="{target_y:.1f}" stroke="{AMBER}" stroke-width="1.2"/>')
    parts.append(f'<circle cx="{xs[16]:.1f}" cy="{yy(-1):.1f}" r="4.0" fill="{AMBER}"/>')
    parts.append(f'<text x="{xs[16]:.1f}" y="{yy(-1)+13:.1f}" text-anchor="middle" font-size="7.1" font-weight="700" fill="{AMBER}">−17</text>')
    parts.append(f'<circle cx="{xs[16]:.1f}" cy="{yy(4):.1f}" r="4.0" fill="{AMBER}"/>')
    parts.append(f'<text x="{xs[16]:.1f}" y="{yy(4)-7:.1f}" text-anchor="middle" font-size="7.1" font-weight="700" fill="{AMBER}">63</text>')
    parts.append(f'<text x="{xs[16]:.1f}" y="186" text-anchor="middle" font-size="6.8" fill="{AMBER}">D+1</text>')

    parts.append(f'<line x1="{xs[16]:.1f}" y1="{yy(-1):.1f}" x2="{xs[17]:.1f}" y2="{yy(2):.1f}" stroke="{TEAL}" stroke-width="1.5"/>')
    parts.append(f'<line x1="{xs[16]:.1f}" y1="{yy(4):.1f}" x2="{xs[17]:.1f}" y2="{yy(2):.1f}" stroke="{TEAL}" stroke-width="1.5"/>')
    parts.append(f'<circle cx="{xs[17]:.1f}" cy="{yy(2):.1f}" r="5.5" fill="{TEAL}"/>')
    parts.append(f'<text x="{xs[17]:.1f}" y="{yy(2)+2.5:.1f}" text-anchor="middle" font-size="6.7" font-weight="700" fill="#FFFFFF">62</text>')
    parts.append(f'<text x="{xs[17]:.1f}" y="186" text-anchor="middle" font-size="6.8" font-weight="700" fill="{TEAL}">D</text>')
    parts.append(f'<text x="{xs[17]:.1f}" y="198" text-anchor="middle" font-size="6.8" font-weight="700" fill="{TEAL}">(1)</text>')
    return svg_wrap(w, h, "\n".join(parts), "보조정리 seed의 17진법 몫 점화식(t = 4,641 → 4,624, Python 계산). r = 0에서 {−1, 0, 4} 세 몫만 살아남고, 비용 17(−17, 63)과 비용 16을 거쳐 단 하나의 값 62로 붕괴한다.", "그림 6.")


# ---------------------------------------------------------------------------
# SVG 7: Scale tower k_0 -> k_1 -> k_2 -> k_3 -> ...
# ---------------------------------------------------------------------------
def svg_scale_tower() -> str:
    w, h = 720, 146
    parts = [
        f'<text x="360" y="20" text-anchor="middle" font-size="9.6" font-weight="700" fill="{INK}">§§6–8 파라미터 스케일 탑: 두 번의 중간 강하(§7) → 무한 지수탑(§8)</text>',
        f'<line x1="48" y1="68" x2="672" y2="68" stroke="{INK}" stroke-width="2.0"/>',
    ]
    nodes = [
        (68, "k₀ = D/4+3", "§6 seed\nP₀(Dk₀−1) [17: 111]", TEAL),
        (216, "k₁ = (b^{k₀}−1)/D", "§7 1차 중간\nP₀(Dk₁−1)", AMBER),
        (376, "k₂ = (b^{k₁}−1)/D", "§7 2차 중간\nP₀(Dk₂−1)", AMBER),
        (532, "k₃ = b^{k₂}", "§8 두-구간 강하\nP₀ & P₁(Db^{k₂})", INK),
        (658, "k_{i+1} = b^{k_i}", "§9 임베딩\n정리 1 완결", TEAL),
    ]
    for x, top, bot, col in nodes:
        parts.append(f'<circle cx="{x}" cy="68" r="6.5" fill="{col}" stroke="#FFFFFF" stroke-width="1.5"/>')
        parts.append(f'<text x="{x}" y="52" text-anchor="middle" font-size="8.4" font-weight="700" fill="{col}">{top}</text>')
        for li, line in enumerate(bot.split("\n")):
            parts.append(f'<text x="{x}" y="{90+li*14}" text-anchor="middle" font-size="7.7" fill="{SLATE}">{line}</text>')
    parts.append(f'<text x="360" y="135" text-anchor="middle" font-size="7.6" fill="{MUTED}">i = 0, 1에서는 k_{'{i+1}'} = (b^{'{k_i}'}−1)/D (단일-구간 강하, 작은 역순 상계 A₁·A_{{D+2}}),  i ≥ 2부터는 k_{'{i+1}'} = b^{'{k_i}'} (무정렬 상계 R_{{2D}} 가능)</text>')
    return svg_wrap(w, h, "\n".join(parts), "스케일 탑의 진화 구조. 처음부터 §8을 쓰면 계수 D짜리 역순 상계가 폭발하지만, §7의 중간 강하 두 번을 거치면 b^{b³}을 훌쩍 넘어 거친 상계 R_{2D}가 넉넉히 작동한다.", "그림 7.")


# ---------------------------------------------------------------------------
# SVG 8: Classification of single-river bases + rate exponent 1/D
# ---------------------------------------------------------------------------
def svg_classification() -> str:
    w, h = 720, 162
    parts = [
        f'<text x="195" y="20" text-anchor="middle" font-size="9.4" font-weight="700" fill="{INK}">§10 진법별 최소 강 개수 C(b) — 단일 강 분류</text>',
        f'<line x1="400" y1="14" x2="400" y2="148" stroke="#E2E8F0" stroke-width="1"/>',
        f'<text x="560" y="20" text-anchor="middle" font-size="9.4" font-weight="700" fill="{INK}">§11 정량 지수 1/D = 1/(b−1)</text>',
    ]
    cb = [(2,1,TEAL),(3,1,TEAL),(4,2,INK),(5,1,TEAL),(6,2,INK),(7,2,INK),(8,3,ROSE),(9,1,TEAL),(10,3,ROSE),(17,1,AMBER),(33,1,AMBER)]
    for i, (b, c, col) in enumerate(cb):
        x = 18 + i * 33
        bh = c * 22
        parts.append(f'<rect x="{x}" y="{120-bh}" width="24" height="{bh}" rx="3" fill="{col}"/>')
        parts.append(f'<text x="{x+12}" y="{120-bh-4}" text-anchor="middle" font-size="8" font-weight="700" fill="{col}">{c}</text>')
        parts.append(f'<text x="{x+12}" y="135" text-anchor="middle" font-size="7.6" fill="{SLATE}">{b}</text>')
    parts.append(f'<text x="195" y="152" text-anchor="middle" font-size="7.3" fill="{MUTED}">청록: 개별 증명(2,3,5,9) · 주황: 본 논문(2^α+1, α≥4)</text>')

    # Right panel: exponent 1/D bar (2: 1/2, 3: 1/2, 5: 1/4, 9: 1/8, 17: 1/16, 33: 1/32)
    exps = [("b=3 (1/2)", 0.5, TEAL), ("b=5 (1/4)", 0.25, TEAL), ("b=9 (1/8)", 0.125, INK), ("b=17 (1/16)", 0.0625, AMBER), ("b=33 (1/32)", 0.03125, ROSE)]
    for i, (lbl, val, col) in enumerate(exps):
        y = 38 + i * 21
        bw = max(5, val * 300)
        parts.append(f'<text x="488" y="{y+11}" text-anchor="end" font-size="7.8" fill="{SLATE}">{lbl}</text>')
        parts.append(f'<rect x="496" y="{y}" width="{bw:.1f}" height="14" rx="2.5" fill="{col}"/>')
        parts.append(f'<text x="{496+bw+5:.1f}" y="{y+11}" font-size="7.4" fill="{col}">{val:.4g}</text>')
    parts.append(f'<text x="560" y="152" text-anchor="middle" font-size="7.3" fill="{MUTED}">O(X loglog X / (log X)^{{1/D}}) — 진법이 커질수록 완만</text>')
    return svg_wrap(w, h, "\n".join(parts), "왼쪽: b = 2^α+1에서만 모든 강이 하나로 합류한다(따름정리 oneclass). 오른쪽: 명제 rate의 로그 지수 1/D는 b = 17에서 1/16로 급격히 작아진다.", "그림 8.")


# ---------------------------------------------------------------------------
# HTML Body (raw string + SVG placeholders)
# ---------------------------------------------------------------------------
BODY_TEMPLATE = r"""
<header class="cover">
  <div class="kicker">GENERAL DIGITAL RIVERS &nbsp;/&nbsp; NOTE 03 &nbsp;/&nbsp; PROOF COMPANION</div>
  <h1>$b = 2^\alpha + 1$ 진법 디지털 강<br/>증명 동반 해설서</h1>
  <p class="subtitle">동역학 용어·위상 정렬·17진법 손계산 예시부터 무한 스케일 탑과 Lean 4 대응표까지</p>
  <div class="meta">
    <span>기준 문서: <code>DigitalRiversOneAboveAPowerOfTwo.tex</code> (Zenodo <code>doi:10.5281/zenodo.25529970</code>)</span>
    <span>형식화: <code>power_family/lean/</code> (Lean 4.19.0 core-only, 표준 공리 3개)</span>
  </div>
</header>

<div class="toc-grid">
  <div><b>0부</b> 정의 · 용어 · 위상 정렬 · 17진법 예시</div>
  <div><b>1부</b> 정리 목록(무증명) → 정리 1 도출</div>
  <div><b>§2</b> 순방향 비교 (4자리 장벽 · 4M 수축)</div>
  <div><b>§3</b> 역순 비교 (2자리 M+13D · R<sub>2D</sub>)</div>
  <div><b>§4</b> 정렬 복귀 (예외 없음!) · cap</div>
  <div><b>§5</b> 고정 피벗 Δ · 17진법 48,641</div>
  <div><b>§6</b> 짧은 단어 seed (몫 점화식)</div>
  <div><b>§§7–8</b> 중간 강하 k₀→k₁→k₂ · 고차 강하</div>
  <div><b>§9</b> 세 구간 (c+D−1, c, c+1)</div>
  <div><b>§10</b> 단일 강 진법 완전 분류</div>
  <div><b>§11</b> 정량 한계 (log X)<sup>1/D</sup></div>
  <div><b>Lean</b> 선언 대응표 · 미세 차이</div>
</div>

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 0</span>모든 정의, 용어, 실제 17진법 예시 모음</div>

<h2>0.1 문제의 본질: $b = 2^\alpha + 1$과 합류</h2>
<p>정수 $\alpha \ge 4$에 대하여 $D := 2^\alpha$, $b := D + 1 = 2^\alpha + 1$로 둔다. 따라서 $D \ge 16$, $b \ge 17$이며 처음 세 진법은 <b>17, 33, 65진법</b>이다. 모든 로그는 별도 표기가 없는 한 밑이 $b$다($\log = \log_b$). 구간은 모두 정수 구간.</p>
<ul>
  <li><b>$b$진 자릿수 합 $s(x)$:</b> $s(0) = 0$, $s(bq + r) = s(q) + r$ ($0 \le r &lt; b$). 예: 17진법에서 $s(17)=1$, $s(16)=16$, $s(288)=32$ ($288 = 16\cdot 17 + 16$).</li>
  <li><b>사상 $F$, $T_e$, 반복 합성 $T_e^i(x)$:</b>
    $F(x) := x + s(x)$, &nbsp;$T_e(x) := F(x) + e$ ($e \in \mathbb{N}$), &nbsp;$T_e^0(x) := x$, &nbsp;$T_e^{i+1}(x) := T_e(T_e^i(x))$.</li>
  <li><b>합류(meeting):</b> 어떤 $i, j \in \mathbb{N}$에 대해 $T_e^i(x) = T_e^j(y)$이면 두 궤도가 만난다(걸음 수 $i, j$는 달라도 된다).</li>
</ul>

<div class="thm">
  <span class="thm-head">정리 1 (주정리).</span>
  모든 정수 $\alpha \ge 4$, 고정된 정수 $e \ge 0$, 그리고 $b = 2^\alpha + 1$진법의 모든 $x, y \ge 1$에 대하여 $T_e^i(x) = T_e^j(y)$를 만족하는 $i, j \in \mathbb{N}$이 존재한다. ($e &gt; 0$이면 $0$ 출발도 허용.)
</div>

<div class="box insight">
  <div class="box-title">왜 하필 $b = 2^\alpha + 1$인가?</div>
  모든 자리값이 $\bmod (b-1)$에서 $1$이므로 $s(x) \equiv x \pmod{b-1}$, 따라서 $T_e(x) + e \equiv 2(x + e) \pmod{b-1}$. 만약 $b-1$에 홀수 약수 $p &gt; 1$이 있으면 $x+e \equiv 0$과 $y+e \equiv 1 \pmod p$인 궤도가 영원히 분리된다! 반면 $b-1 = D = 2^\alpha$이면 $2$를 곱할 때마다 불일치가 2배씩 커지다 <b>$\alpha$스텝 만에 법 $D$에서 완전히 사라진다.</b>
</div>

<h2>0.2 동역학 용어사전 (17진법 작은 예시)</h2>
<p>예시 규칙($b = 17$): $x$를 <code>20</code>에서 시작해 클럭 $i = 0, \dots, 6$마다 $x_{\text{다음}} = \max\{20,\; G(x) - s(i)\}$를 적용한다.</p>
<ul>
  <li><b>상태:</b> 지금 다루는 정수 값 $x$. &nbsp;<b>한 스텝 / 업데이트:</b> 규칙을 한 번 적용해 $x'$를 만드는 한 걸음(또는 그 점화식).</li>
  <li><b>클럭 $i$ (또는 $t$):</b> 식에 들어가는 시간 번호(순방향은 증가, 역순은 $b^n-1 \to 0$ 감소). &nbsp;<b>비용:</b> 식에서 빼는 항 $s(i)$.</li>
  <li><b>바닥 $H$와 리셋:</b> 매 스텝 뒤 $\max\{H, \cdot\}$로 거는 최솟값 하한. 계산값이 $H$ 이하로 떨어지면 다시 $H$로 붙잡아 둔다.</li>
  <li><b>재진입:</b> 어떤 구간(예: $[0, P)$) 밖에 나갔던 궤도가 다시 안으로 들어오는 사건.</li>
</ul>
<table class="book">
  <tr><th>클럭 $i$</th><th>현재 $x$</th><th>$G(x)$</th><th>비용 $s_{17}(i)$</th><th>$G(x) - s_{17}(i)$</th><th>바닥 20 적용 후 $x'$</th></tr>
  <tr><td>0</td><td>20</td><td>32</td><td>0</td><td>32</td><td>32</td></tr>
  <tr><td>1</td><td>32</td><td>48</td><td>1</td><td>47</td><td>47</td></tr>
  <tr><td>2</td><td>47</td><td>62</td><td>2</td><td>60</td><td>60</td></tr>
  <tr><td>3</td><td>60</td><td>72</td><td>3</td><td>69</td><td>69</td></tr>
  <tr><td>4</td><td>69</td><td>86</td><td>4</td><td>82</td><td>82</td></tr>
  <tr><td>5</td><td>82</td><td>100</td><td>5</td><td>95</td><td>95</td></tr>
  <tr><td>6</td><td>95</td><td>110</td><td>6</td><td>104</td><td>104</td></tr>
</table>

<h2>0.3 이진법과 달라지는 결정적 무기: 위상 정렬 (Phase alignment)</h2>
<p>큰 진법에서는 자리올림 한 번에 $s$가 최대 $D = b - 1$만큼 떨어지지만, 그 대신 엄청난 무기 두 개를 얻는다.</p>
<ol>
  <li><b>자동 위상 정렬:</b> 예를 들어 <code>(diag)</code>에서 $v_{i+1} - (i+1) \equiv 2(v_i - i) \pmod D$이므로 불일치가 매 스텝 2배가 된다. $D = 2^\alpha$라 <b>정확히 $\alpha$스텝 안에 법 $D$ 나머지가 0</b>! (예: $\alpha=4, D=16$에서 오차 <code>3 → 6 → 12 → 8 → 0</code>.)</li>
  <li><b>같은 위상 안에서의 단조성 ($b^3$ 미만):</b> $x$에 $D = b - 1$을 더하면 세 자리 이하($x + D &lt; b^3$)에서 자리올림이 최대 2번뿐이라 $s$ 변화가 $-D$ 이상이다(0회: $+D$, 1회: $0$, 2회: $-D$). 따라서 $F(x+D) - F(x) = D + (s(x+D)-s(x)) \ge 0$!</li>
</ol>

__SVG_PHASE_MONO__

<h2>0.4 단조 포락선 $G(x)$와 기초 항등식</h2>
<p>$0 \le z &lt; b^p$에 대해 $s(qb^p+z)=s(q)+s(z)$, $s(b^p-1-z)=Dp-s(z)$. $G(x) := \max_{0 \le u \le x} F(u)$로 두면 양의 정수 $P$와 모든 $z \ge 0$에 대해</p>
<div class="disp">$$G(P + z) \le \max\{G(P - 1),\; P + s(P) + G(z)\} \tag{1}$$</div>
<p>($b^p \mid P$, $z &lt; b^p$이면 등호). 예: $b=17, P=289, z=10 \implies G(299) = 320 = \max\{G(288)=320,\; 289+1+G(10)=310\}$.</p>

<h2>0.5 핵심 재귀식 3형제 — 왜 나왔고 실제로 어떻게 움직이는가</h2>
<ol>
  <li><b>순방향 비교 <code>(forw)</code> (§§2, 5, 9):</b> $x' \le F(x) - s(i) - c$ ($c \ge 0$, $i=0,1,2,\dots$). 정렬 조건은 $x \equiv i + c + 1 \pmod D$ (등호면 $\alpha$스텝 후 자동 정렬). <code>(diag)</code>에서 $i = db^j + t$ ($1 \le d \le D$)로 쓰면 정확히 <code>(forw)</code> ($c = d - 1$)가 된다.</li>
  <li><b>대각선 재귀 <code>(diag)</code> (§§2, 4, 5, 7–9):</b> $v_{i+1} = F(v_i) + 1 - s(i)$ ($v_i \ge 0$). 원본 $T_c(qA+y)$ ($A=b^h, c=A-Dh-1$)에서 양·음 가지 여좌표($A-1-y$, $-1-y$)를 잡으면 저절로 튀어나온다! 직선 $v_i = i$가 정확한 해, 정렬 위상은 $v_i \equiv i \pmod D$, $v_i \ge i$인 시각이 <b>체크포인트</b>.</li>
  <li><b>역순(감소) 비교 <code>(rev)</code> (§§3, 4, 7–9):</b> 클럭을 $i = b^n-1, \dots, 0$으로 내리며 $x' \le F(x) + c - s(i)$.
    <b>무정렬 상한 $R_c(H)$</b>는 위상 제한 없이(큰 스케일용), <b>정렬 상한 $A_c(H)$</b>는 $x \equiv i - c - 1 \pmod D$를 지키며(작은·중간 스케일용 2자리 장벽 <code>M+13D</code>!) 잰 최댓값이다.</li>
</ol>

__SVG_B17_DIAG__

<h2>0.6 스케일 수열, 부호 재귀 <code>(signed)</code>, 기호 빠른 색인</h2>
<ul>
  <li><b>상수들:</b> $M=b^2$, $B=b^3$, $V=B+M$, $U=V+b$, $H_*=8b$, $k_0=D/4+3$, $H_1=(2k_0+2)D$, $p_*=k_0+3$, $P=b^{p_*}$, $\Delta=(D(p_*-1)+1)(M+2b)$, $H=3(b^{k_0}-1)$. (17진법: $M=289, B=4913, U=5219, H_*=136, k_0=7, H_1=256, p_*=10, \Delta=46835$.)</li>
  <li><b>스케일 수열:</b> $k_0 = D/4+3$, &nbsp;$k_1 = (b^{k_0}-1)/D$, &nbsp;$k_2 = (b^{k_1}-1)/D$, &nbsp;$k_{i+1} = b^{k_i}$ ($i \ge 2$).</li>
  <li><b>부호 재귀 <code>(signed)</code> 및 $\mathcal{P}_e(K)$:</b> $U(K) = b^{\lfloor K/(2D)\rfloor}$, $W(K) = b^{\lfloor K/(5D)\rfloor}$, $e \in \{0,1\}$, $K+1-e \equiv 0 \pmod D$. 클럭 $t = U(K), \dots, 1$로 내리며
    $$y' = \begin{cases} F(y) - s(t - 1) &amp; (y \ge 0), \\ y + K - s(-1 - y) - s(t - 1 + e) &amp; (y &lt; 0). \end{cases} \tag{signed}$$
    <b>$\mathcal{P}_e(K)$</b>: 모든 초기 $|y| \le W(K)$가 $t=1$ 직후 동일한 최종값을 낸다.</li>
</ul>

<table class="book">
  <tr><th style="width:30%;">기호</th><th>한 줄 뜻</th><th style="width:12%;">위치</th></tr>
  <tr><td>$D, b, s(x), F, T_e$</td><td>$D=2^\alpha, b=D+1$, 자릿수 합, $x+s(x)$, $F(x)+e$</td><td>§0.1</td></tr>
  <tr><td>$G(x)$, 식 <code>(1)</code></td><td>단조 포락선 $\max_{u\le x} F(u)$, 피벗 분해</td><td>§0.4</td></tr>
  <tr><td><code>(forw)</code>, <code>(diag)</code>, <code>(rev)</code></td><td>순방향 / 대각선 / 역순 비교 재귀식</td><td>§0.5</td></tr>
  <tr><td>$R_c(H), A_c(H)$</td><td>무정렬 / 정렬 역순 최댓값 상한</td><td>§0.5</td></tr>
  <tr><td>$k_0, k_1, k_2, k_i$, <code>(signed)</code>, $\mathcal{P}_e(K)$</td><td>스케일 수열 / 부호 재귀 / 합류 성질</td><td>§0.6</td></tr>
</table>

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 1</span>뼈대 먼저 보기: 주 정리들이 정리 1을 어떻게 만드는가</div>

<div class="box const">
  <div class="box-title">2진법과 달라진 세 난관 → 세 해법</div>
  ① <b>위상 망각 발산:</b> $s$가 $D$씩 뛰어 $G$만 쓰면 장벽이 깨짐 → <b>법 $D$ 위상 정렬 + $b^3$ 미만 단조성</b> (§§2–3).<br/>
  ② <b>단일 준비 구간의 조기 재진입:</b> 시간 척도 $b^{j+1}$이 커져도 고정 피벗 $P=b^{p_*}$를 늦게 넘겨야 함 → <b>끝점 간격 $\Delta$</b> (§5).<br/>
  ③ <b>첫 척도 <code>R_D</code> 폭발:</b> 바로 2-구간 강하를 걸면 역순 계수가 $D$에 비례해 폭증 → <b>$k_0 \to k_1 \to k_2$ 두 번의 중간 강하</b> (§7).
</div>

__SVG_ARCH__

<h2>1.1 핵심 정리 목록 (증명은 2부에서)</h2>
<table class="book">
  <tr><th style="width:27%;">정리</th><th>진술 (증명 생략)</th></tr>
  <tr><td><b><code>bar</code> · <code>smallf</code></b> (§2)</td><td>$c=0$ 정렬 순방향(시작 $\le M$)은 $b^4$까지 $\le U$. 작은 바닥($H_*$ 또는 정렬 $H_1$)은 피크 $&lt; 2B$, 모든 $b^j$ ($j \ge 4$)에서 바닥 복귀.</td></tr>
  <tr><td><b><code>power</code> · <code>smalllag</code></b> (§2)</td><td>등호 <code>(forw)</code>에서 $[0, b^p]$ 출발은 피크 $\le b^{4p}$, $j \ge 8p+1$에서 복귀. 대각선 아래 엄밀 지연(또는 $M+2b$ 이후 $\le Dp_*$)은 $b^4$ 이후 $\le H_1$.</td></tr>
  <tr><td><b><code>arev</code> · <code>coefs</code></b> (§3)</td><td>$H \le M \implies A_1(H) \le M+13D$, $A_{-1}(H) \le M+2D$. 또 $A_1(b^p) \le b^{6p}$ ($p \ge 2$), $A_{D+2}(M) \le b^{2^{D+5}}$, $R_{2D}(X) \le b^{X/(20D)}$ ($X \ge b^{b^3}$).</td></tr>
  <tr><td><b><code>check</code> · <code>cap</code></b> (§4)</td><td>$E=db^n$에서 정렬 체크포인트는 반드시 상단 탈출($i \le 4$는 무정렬도 가능). <code>0</code> 없는 접두사 $q$의 $[P, P+N]$ ($n \ge 8$)에 갇히면 $v_{P+N} \le P+(1-1/(2b))N$.</td></tr>
  <tr><td><b><code>gap</code> · <code>trap</code></b> (§5)</td><td>$b^{j+1}$ ($j \ge p_*$) 직전 $b^4$스텝 동안 $v_i \le P+2B$이면 끝점 $v \le P-\Delta$. 엄밀 지연 궤도가 $\le H$로 들어가면 모든 $b^n \ge P$에서 $v \le P-\Delta$.</td></tr>
  <tr><td><b><code>seed</code></b> (§6)</td><td>$k_0=D/4+3$, $K=Dk_0-1, e=0$, $t=B$에서 $-3D-3 \le y \le M+13D, y \equiv -1 \pmod D$ 전체가 $t=Db^2$에서 <b>한 값 $D(k_0-3)-2$</b>로 일치.</td></tr>
  <tr><td><b><code>single</code></b> (§7)</td><td>$\mathcal{P}_0(Dk_1-1)$과 $\mathcal{P}_0(Dk_2-1)$이 성립한다.</td></tr>
  <tr><td><b>명제 <code>ascent</code></b> (§8)</td><td>모든 $i \ge 2$에 대해 <b>$\mathcal{P}_0(Dk_i-1)$과 $\mathcal{P}_1(Db^{k_i})$</b>가 모두 성립한다.</td></tr>
  <tr><td><b><code>trans</code></b> (§9)</td><td>$v_{q+1}=F(v_q)-(D-2)-s(q)$가 $[0, A)$에 갇히면 $v_A \le DQ + H^4$.</td></tr>
</table>

<h2>1.2 상기 정리들이 참이면 정리 1이 즉시 성립한다 (§9 완결 도출)</h2>
<p>$i \ge 3$을 고르고 $h := b^{k_i}$, $A := b^h$, $Q := A/b$, $c := A - Dh - 1$, $d := c - 1$, $H := b^{\lceil \log(4Dh)\rceil}$, $J := b^{8\log H+1}$로 둔다.</p>

__SVG_THREE_INTERVALS__

<ol>
  <li><b>세 연속 구간:</b> $[0, DA^2]$에서 $T_d$로 출발해 $DA^2$를 넘으면 오차 $&lt; A+Dh+D$. 폭 $A^2$짜리 세 구간은 앞자리가 <code>D, b, b+1</code>이라 유효 이동항이 <b>$(c+D-1, c, c+1)$</b>이다. 이동항 $c+\epsilon$, 상대 위치 $qA+y$에서 양수 여좌표 $v=A-1-y$ (클럭 $q$)와 음수 여좌표 $v=-1-y$ (클럭 $q-1$)가 모두 $v' = F(v) + 1 - \epsilon - s(i)$를 따른다.</li>
  <li><b>구간 1 ($\epsilon=D-1$):</b> <code>trans</code>로 $y_A \ge Q-1-H^4$ 또는 작은 좌표($y \le Dh+h/2$ 행 0, $y \le Dh+D$ 행 1)만 구간 2로 넘어간다.</li>
  <li><b>구간 2 ($\epsilon=0$):</b> 큰 행 0 출발은 <code>check</code>가 늦은 진입을 강제. 작은 출발은 행 2 안에 음수 진입하며 유일한 아래 진입 $(1,0)$도 행 4에서 $v_4 = Dh-s(4) \ge 4$라 <code>check</code>가 재표기($(q+1)A-1-v'=qA-1-(v'-A)$)를 강제! 결국 모든 궤도가 띠 $(b+1)A^2 + y_0$ ($-H^4-1 \le y_0 \le Dh+h/2$)를 방문한다.</li>
  <li><b>구간 3 ($\epsilon=1$)과 $\mathcal{P}_1(Dh)$:</b> $j=0 \to 1$에서 $-2H^4 \le y_1 \le Dh$. $1 \le j &lt; A$에서 $t := A - j$로 두면 <b>정확히 <code>(signed)</code>의 $(Dh, e=1)$</b>! 양수는 <code>coefs</code>($R_{2D-2}(Dk+2D)&lt;h/2$), 음수는 <code>power</code>(바닥 $H^5 \implies w \le H^{20}$)가 $(-A, A)$ 안에 가둔다. <b>명제 <code>ascent</code>의 $\mathcal{P}_1(Dh)$</b>가 $(b+3)A^2$ 아래 <b>단일 공통점</b>으로 모은다!</li>
  <li><b>임의의 고정 $e \ge 0$:</b> $d &gt; e$인 큰 척도를 골라 $L=2h+2, V=b^L, R=\sum_{i=0}^{d-e-1} b^i$로 두면 $[1, RV]$ 전체가 $RV$ 통과 뒤 이동항 $d$인 구간에 진입해 한 점에서 만난다. $R \to \infty$이므로 정리 1 완결! $\square$</li>
</ol>

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 2</span>각 절의 상세 증명과 사고 과정</div>

<h2>§2. 순방향 비교 (<code>bar</code>, <code>smallf</code>, <code>power</code>, <code>smalllag</code>)</h2>
<ul>
  <li><b>4자리 장벽 (<code>bar</code>):</b> $i &lt; B-M$에서 $x \le i+M$으로 $x_{B-M} \le B$; $[B-M, B)$에서 $B+2D$ 보존 후 비용 $3D$가 $x_B \le B+1$; $[B, V)$에서 $x \le B+t+b$ 보존, 끝점 $x_V \le V+1$; $[V, b^4)$에서 $s(i)=2$인 곳은 $V$와 $2B$뿐인데 $V$는 직전 바운드, $2B-1$은 비용 $1+3D$가 차단 → 전 구간 $\le U$!</li>
  <li><b>복귀 (<code>smallf</code>):</b> 마지막 $4M$스텝($u=b^4-1-i$)의 정렬 증가량 상한은 $1 + D(\lfloor s(u)/D \rfloor - 1)$. 합계는 정확히 <b>$4M + D(16 + 4D - 2D^2)$</b>! ($D=16$: $U + \text{drift} = 5219 - 5756 = \mathbf{-537 &lt; 0}$, $D=32$: $\mathbf{-19513 &lt; 0}$.) 끝 구간 비용 $\ge 2D-3$이 재상승을 막아 모든 $b^j$ ($j \ge 4$)에서 복귀.</li>
  <li><b>큰 바닥 (<code>power</code>) &amp; 엄밀 지연 (<code>smalllag</code>):</b> $p \ge 8$은 $a=4p-1, P=b^a, J=a-\lceil\log(8Dp)\rceil, p'=\lceil\log(4Dp)\rceil$ 강한 귀납법($J \ge 8p'+1$). 엄밀 지연은 $v_M \le M-D$, $[M,B)$에서 $s(i)=2$인 $M+1, M+b, 2M$ 중 앞 둘은 엄밀 지연(또는 $M+2b$ 이후 진입)이, 셋째는 $s(2M-1)=2D+1$이 차단한다.</li>
</ul>

__SVG_B17_FORWARD__

<h2>§3. 역순 비교 (<code>arev</code>, <code>coefs</code>)</h2>
<p>정렬 버전 <code>arev</code>($c \le 1, H \le M$)는 $z = x - M, a = s(i) - c - 1$에서 $a \ge 1$이면 $z \le D - 1$을 보존한다($c = -1$은 $i=0$만 주의하면 $M+2D$). $c=0,1$에서는 $s(q) \le c+1$인 "낮은 블록"이 최대 3연속($l=0,1,2$)으로 나타나며, 카운터 $w$가 $z \le Dw + a - 1$ 아래에서 <b><code>3 → 6 → 13</code></b>까지만 팽창한다. 다음 높은 블록($s(q) \ge D$) 13스텝 안에 $D-1$ 장벽으로 복귀!</p>

__SVG_B17_REVERSE__

<p>계수 올리기 <code>coefs</code>는 $n_0 = \lceil 3\ell/2 \rceil + \lceil (\max(0,c)+1)/D \rceil$에서 앞 $u \le b^\ell$스텝 변화량이 $\le (D\ell + c - Dn)u + \sum s(j) \le -u$로 바닥에 꽂히며, $A_1(b^p) \le b^{6p}$ ($p \ge 2$), $A_{D+2}(M) \le b^{2^{D+5}}$ (지수 16에서 $D+1$회 2배), $R_{2D}(X) \le b^{X/(20D)}$ ($X \ge b^{b^3}$)를 낳는다.</p>

<h2>§4. 정렬 복귀 (<code>check</code>)와 엄밀 지연 상한 (<code>cap</code>)</h2>
<ul>
  <li><b>예외가 사라진 <code>check</code>:</b> 2진법의 골칫거리 <code>(6, 1, 0)</code>이 위상 정렬 덕분에 <b>완전히 증발</b>한다! 체크포인트 상실 조건 $0 &lt; Dk - 1 - (u+z) - s(z) - s(u-1)$에서 $D \mid (u+z)$ 및 $s(z)+s(u-1) \ge D-1$이 곧바로 $k \ge 3$을 강제한다. $k=3$은 지연 최대 $2D$, $k \ge 4$는 <code>arev</code>($H \le M$) 또는 <code>coefs</code>($H &gt; M$, 피벗 $2P$ / $bP$)로 경계 $C$ 이후 $D-1$스텝 안에 회복!</li>
  <li><b><code>0</code> 없는 접두사 <code>cap</code>:</b> $q \ge 1$의 모든 자릿수가 0이 아닐 때 $[P, P+N]$ ($n \ge 8$)에 갇히면 $v_{P+N} \le P + (1 - 1/(2b))N$. 기저 $n=8$은 <code>smalllag</code>($H_1$), 귀납 $n \ge 9$는 $C = P+DN/b$로 잘라 $9..16$, $17..30$, $n \ge 31$ 세 구간의 지연 하계로 끝점을 누른다.</li>
</ul>

<h2>§5. 고정 피벗과 끝점 간격 $\Delta$ (<code>gap</code>, <code>trap</code>)</h2>
<p>$P = b^{p_*}$ ($p_* = D/4 + 6$)를 고정한 채 시간 척도 $b^{j+1}$이 무한히 커지므로, 매 블록 마지막 $b^4$스텝에서 $y = P - 1 - v_i \ge \Delta$를 회복해야 한다. 한 그룹(길이 $M$)에서 $s(y) \ge h$, $\ell = q+e-h$, $J = D/2 - 2 - \ell \ge 0$이면 이득은 $(M-1)(J+1/2) - 1$.</p>
<table class="book">
  <tr><th>케이스</th><th>블록 $q = 3 \to 2 \to 1 \to 0$ 전이</th><th>최종 하한 vs $\Delta$</th></tr>
  <tr><td><b>일반 $D \ge 32$</b></td><td>레벨 비율 $32m/D$: <b>$0 \to 2 \to 5 \to 10 \to 14$</b> ($r_0 = 12, 15, 19, 25$)</td><td>$y \ge Y_{14D/32} &gt; \Delta$</td></tr>
  <tr><td><b>최소 진법 $D = 16$ ($b=17$)</b></td><td>그룹당 $143 + 288(j+a)$: <b>$3989 \to 11658 \to 22348 \to 48641$</b></td><td><b>$48,641 &gt; 46,835 = \Delta$</b></td></tr>
</table>

__SVG_B17_GAP__

<h2>§6. 짧은 동기화 단어 <code>seed</code> ($k_0 = D/4 + 3$)</h2>
<p>$K = Dk_0 - 1, e = 0$에서 $t = B$부터 $T = (Db+1)b$까지 내려오면 $-3D \le y \le K+D, y \equiv -1 \pmod D$로 압축된다. 이어서 $b$개 비용 $2D, 2D-1, \dots, D$에 맞춰 $y = Dv + r$ ($r = D-1, \dots, 0$)로 몫 $v$를 쓰면</p>
<div class="disp">$$v' = \begin{cases} v - 1 + [v &gt; r] &amp; (v \ge 0), \\ v + k_0 - 2 - [-v + r &gt; D] &amp; (v &lt; 0). \end{cases} \tag{quot}$$</div>
<p>$r = k_0 - 3$에서 $v \in [-1, k_0 - 3]$. $0 \le v \le r$은 나란히 1씩 줄고, $v=-1$은 $k_0-3$으로 튀어 고정된다. 따라서 $r = 0$에 남는 몫은 <b>$\{-1, 0, k_0-3\}$</b>뿐! 비용 $D+1$이 $\{D(k_0-3)-1, -D-1\}$ 두 개로, 마지막 비용 $D$가 <b>단 하나의 값 $D(k_0-3)-2$</b>로 접는다.</p>

__SVG_B17_SEED__

<h2>§§7–8. 두 번의 중간 강하 (<code>single</code>)와 고차 강하 (<code>ascent</code>)</h2>
<p><code>k₀ → k₁ → k₂</code>는 $k_{i+1} = (b^{k_i}-1)/D$($K = b^{k_i}-2 = Dk_{i+1}-1$)로 단일 구간만 써서 각각 <code>seed</code>와 첫 단계를 복사한다. 이어서 $i \ge 2$부터 $k_{i+1} = b^{k_i}$로 전환해 두 연속 구간($t=(2b-1)N-j, bN-j$)으로 압축한 뒤, $t = DN/b + u$에서 $\mathcal{P}_0(Dk_i - 1)$ 복사본을 꺼내 <b>$\mathcal{P}_0(Dk_i - 1)$과 $\mathcal{P}_1(Db^{k_i})$를 동시에</b> 얻는다.</p>

__SVG_SCALE_TOWER__

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 3</span>§10 전체 진법 분류 · §11 정량 한계 · Lean 4 대응표</div>

<h2>§10. 단일 강 진법 완전 분류 &amp; §11. 정량 합류 한계</h2>
<div class="thm">
  <span class="thm-head">따름정리 (<code>oneclass</code>, §10).</span>
  임의의 $b \ge 2$와 고정된 $e \ge 0$에 대해: (1) 모든 양의 $T_e$-궤도가 서로 만난다 $\iff$ (2) 어떤 $\alpha \ge 0$에 대해 $b = 2^\alpha + 1$.
</div>
<p>정리 1이 $\alpha \ge 4$($b \ge 17$)를 전부 해결하므로 남은 진법은 <b>2, 3, 5, 9</b> 네 개뿐이며, 통합 프로젝트 <code>all_bases/lean/Classification.lean</code>에서 각각 <code>Classification.base2</code>, <code>RiverAudit.driftCover</code>, <code>QuinaryAudit.driftCover</code>, <code>Nonary.driftPair</code>로 결합해 완결했다.</p>
<p><b>명제 <code>rate</code> (§11):</b> $b \ge 3, e \ge 0$에서 §9의 무한 척도열 $h$ ($h \mapsto b^h$)가 존재하면, 충분히 큰 $X$에 대해 $[1, X]$의 모든 양의 출발점이 공유하는 점 $J_X$가
$$X \le J_X \le X + O_{b,e}\!\left(\frac{X \log\log X}{(\log X)^{1/D}}\right)$$
를 만족한다. <i>(이 절은 논문에서만 증명된 결과.)</i></p>

__SVG_CLASSIFICATION__

<h2>Lean 4 대응표 (<code>generalization/power_family/lean/</code>)</h2>
<table class="book">
  <tr><th>증명의 역할</th><th><code>PowerFamily.Radix</code> 핵심 선언</th></tr>
  <tr><td>순방향 비교 (§2)</td><td><code>smallWord</code>, <code>lagWord</code>, <code>forward</code></td></tr>
  <tr><td>역순 비교 (§3)</td><td><code>revOne</code>, <code>alignedPower</code>, <code>unalignedLarge</code></td></tr>
  <tr><td>정렬 복귀와 지연 (§4)</td><td><code>returnTheorem</code>, <code>lagCap</code></td></tr>
  <tr><td>고정 피벗과 간격 (§5)</td><td><code>terminalGap</code>, <code>trap</code></td></tr>
  <tr><td>부호 재귀·강하 (§§6–8)</td><td><code>seed</code>, <code>first</code>, <code>second</code>, <code>signed</code></td></tr>
  <tr><td>세 구간 임베딩·주정리 (§9)</td><td><code>neutral</code>, <code>Scene.through</code>, <code>Scene.common</code>, <code>PowerFamily.statement</code></td></tr>
  <tr><td>독립 명세 · 전체 분류 (§10)</td><td><code>FamilyAudit.allDrifts</code>, <code>FamilyAudit.gdrc</code>, <code>Classification.classification</code></td></tr>
</table>

<div class="box insight">
  <div class="box-title">논문 vs Lean 미세 차이 메모 &amp; 공리 검증</div>
  Lean 구현은 순방향 복귀에서 <code>4M</code> 대신 <b><code>5M</code></b>을 세고, <code>check</code>에서 $H \le 2P$ 전체에 피벗 $2P$를 쓴다. 두 경로 모두 위상 정렬, 고정 피벗 $p_*$, 두 번의 중간 강하($k_0 \to k_1 \to k_2$), 물리적 세 구간 임베딩을 공유하며, <code>PowerFamily</code> 25개 · <code>all_bases</code> 21개 공리 보고서가 모두 표준 공리 <code>[propext, Classical.choice, Quot.sound]</code>(또는 부분집합)만 사용한다.
</div>
"""


def render_body() -> str:
    replacements = {
        "__SVG_PHASE_MONO__": svg_phase_mono(),
        "__SVG_B17_DIAG__": svg_b17_diag(),
        "__SVG_ARCH__": svg_architecture(),
        "__SVG_THREE_INTERVALS__": svg_three_intervals(),
        "__SVG_B17_FORWARD__": svg_b17_forward(),
        "__SVG_B17_REVERSE__": svg_b17_reverse(),
        "__SVG_B17_GAP__": svg_b17_gap(),
        "__SVG_B17_SEED__": svg_b17_seed(),
        "__SVG_SCALE_TOWER__": svg_scale_tower(),
        "__SVG_CLASSIFICATION__": svg_classification(),
    }
    out = BODY_TEMPLATE
    for k, v in replacements.items():
        assert k in out, f"Missing placeholder {k}"
        out = out.replace(k, v)
    return out


BODY_HTML = render_body()


def build_html() -> str:
    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8"/>
<title>b = 2^α + 1 진법 디지털 강 증명 동반 해설서</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"></script>
<script>
document.addEventListener("DOMContentLoaded", function() {{
  renderMathInElement(document.body, {{
    delimiters: [
      {{left: "$$", right: "$$", display: true}},
      {{left: "$", right: "$", display: false}}
    ],
    throwOnError: false,
    strict: false
  }});
}});
</script>
<style>
@page {{
  size: A4 portrait;
  margin: 18mm 16mm 18mm 16mm;
  @top-left {{
    content: "b = 2^α + 1 디지털 강 증명 동반 해설서";
    font-family: 'Malgun Gothic', sans-serif;
    font-size: 7.4pt;
    color: {MUTED};
  }}
  @top-right {{
    content: "Based on GDRC Note 03 (doi:10.5281/zenodo.25529970)";
    font-family: 'Malgun Gothic', sans-serif;
    font-size: 7.4pt;
    color: {MUTED};
  }}
  @bottom-center {{
    content: counter(page);
    font-family: 'Malgun Gothic', sans-serif;
    font-size: 8.2pt;
    color: {INK};
    font-weight: 700;
  }}
}}
@page :first {{
  @top-left {{ content: none; }}
  @top-right {{ content: none; }}
}}
* {{ box-sizing: border-box; }}
body {{
  font-family: 'Malgun Gothic', 'Apple SD Gothic Neo', 'Noto Sans KR', sans-serif;
  font-size: 9.15pt;
  line-height: 1.56;
  color: #1E293B;
  margin: 0;
  padding: 0;
}}
header.cover {{
  border-top: 3.5pt solid {TEAL};
  border-bottom: 1pt solid {BORDER};
  padding: 14px 0 13px 0;
  margin-bottom: 14px;
}}
header.cover .kicker {{
  font-size: 7.8pt;
  font-weight: 700;
  letter-spacing: 0.12em;
  color: {TEAL};
  margin-bottom: 5px;
}}
header.cover h1 {{
  font-size: 19.5pt;
  line-height: 1.24;
  margin: 0 0 6px 0;
  color: {INK};
}}
header.cover .subtitle {{
  font-size: 9.9pt;
  color: {MUTED};
  margin: 0 0 8px 0;
}}
header.cover .meta {{
  display: flex;
  flex-wrap: wrap;
  gap: 14px;
  font-size: 7.9pt;
  color: {SLATE};
}}
.toc-grid {{
  display: grid;
  grid-template-columns: repeat(3, 1fr);
  gap: 4px 10px;
  background: {BG};
  border: 0.8pt solid {BORDER};
  border-radius: 5px;
  padding: 8px 11px;
  font-size: 7.8pt;
  color: {SLATE};
  margin-bottom: 14px;
}}
.toc-grid b {{ color: {TEAL}; margin-right: 3px; }}
.part-banner {{
  display: flex;
  align-items: center;
  gap: 9px;
  background: {INK};
  color: #FFFFFF;
  font-size: 11.4pt;
  font-weight: 700;
  padding: 6px 12px;
  border-radius: 4px;
  margin: 18px 0 9px 0;
  border-left: 4pt solid {TEAL};
  break-after: avoid;
}}
.part-tag {{
  font-size: 7.4pt;
  letter-spacing: 0.12em;
  background: {TEAL};
  color: #FFFFFF;
  padding: 1.5px 6px;
  border-radius: 3px;
}}
h2 {{
  font-size: 11.8pt;
  font-weight: 700;
  color: {INK};
  margin: 15px 0 6px 0;
  padding-bottom: 3px;
  border-bottom: 1.2pt solid {TEAL};
  break-after: avoid;
}}
p {{ margin: 0 0 6px 0; text-align: justify; }}
ul, ol {{ margin: 4px 0 7px 0; padding-left: 19px; }}
li {{ margin-bottom: 3.2px; }}
.disp {{ text-align: center; margin: 5px 0; break-inside: avoid; }}
.katex-display {{ margin: 0.28em 0 !important; }}
.katex {{ font-size: 0.96em !important; }}
.thm {{
  background: {INK_LIGHT};
  border-left: 3pt solid {INK};
  padding: 7px 11px;
  margin: 8px 0;
  border-radius: 0 4px 4px 0;
  break-inside: avoid;
}}
.thm-head {{ font-weight: 700; color: {INK}; margin-right: 4px; }}
.box {{
  border-radius: 0 4px 4px 0;
  padding: 7px 11px;
  margin: 8px 0;
  font-size: 8.6pt;
  line-height: 1.5;
  break-inside: avoid;
}}
.box-title {{ font-weight: 700; font-size: 8.5pt; margin-bottom: 3px; }}
.box.insight {{ background: {TEAL_LIGHT}; border-left: 3pt solid {TEAL}; }}
.box.insight .box-title {{ color: {TEAL}; }}
.box.const {{ background: {AMBER_LIGHT}; border-left: 3pt solid {AMBER}; }}
.box.const .box-title {{ color: {AMBER}; }}
table.book {{
  width: 100%;
  border-collapse: collapse;
  font-size: 8.15pt;
  margin: 7px 0 9px 0;
  border-top: 1.2pt solid {INK};
  border-bottom: 1.2pt solid {INK};
  break-inside: avoid;
}}
table.book th {{
  background: {BG};
  color: {INK};
  font-weight: 700;
  padding: 4px 7px;
  border-bottom: 0.7pt solid {SLATE};
  text-align: left;
}}
table.book td {{
  padding: 3.6px 7px;
  border-bottom: 0.4pt solid #E2E8F0;
  vertical-align: top;
}}
figure.fig {{
  margin: 9px 0 10px 0;
  padding: 7px 8px 5px 8px;
  border: 0.7pt solid {BORDER};
  border-radius: 5px;
  background: #FFFFFF;
  break-inside: avoid;
}}
figure.fig figcaption {{
  font-size: 7.7pt;
  color: {MUTED};
  line-height: 1.42;
  margin-top: 4px;
  padding-top: 4px;
  border-top: 0.5pt solid #E2E8F0;
}}
figure.fig .fig-lbl {{ font-weight: 700; color: {INK}; }}
code {{
  font-family: 'Consolas', 'Courier New', monospace;
  font-size: 8.0pt;
  background: #F1F5F9;
  padding: 0.5px 3px;
  border-radius: 2px;
  color: {INK};
}}
</style>
</head>
<body>
{BODY_HTML}
</body>
</html>
"""


def main() -> None:
    out_html = build_html()
    HTML_OUT.write_text(out_html, encoding="utf-8")
    print(f"Wrote {HTML_OUT.name} ({len(out_html):,} bytes)")

    uri = HTML_OUT.resolve().as_uri()
    cmd = [
        str(CHROME),
        "--headless=new",
        "--disable-gpu",
        "--no-pdf-header-footer",
        "--virtual-time-budget=12000",
        f"--print-to-pdf={PDF_OUT}",
        uri,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if res.returncode != 0 or not PDF_OUT.exists():
        raise RuntimeError(f"Chrome failed ({res.returncode}): {res.stderr}")
    print(f"OK  {PDF_OUT.name} ({PDF_OUT.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
