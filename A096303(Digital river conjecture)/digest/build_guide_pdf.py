# -*- coding: utf-8 -*-
"""Build digest/A096303_guide.pdf — an insight-driven Korean reading guide
(proof companion) to A096303_research.tex, with 11 Python-verified SVG diagrams,
KaTeX mathematics, and refined lecture-note typography via headless Chrome.
"""
from __future__ import annotations

import html
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "_build"
BUILD.mkdir(exist_ok=True)
HTML_OUT = BUILD / "A096303_guide.html"
PDF_OUT = ROOT / "A096303_guide.pdf"
CHROME = Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe")

# Color palette (matching A096303_research.tex teal + ink + warm accents)
TEAL = "#00685F"
TEAL_LIGHT = "#E6F2F0"
INK = "#15354D"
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
# Exact arithmetic helpers (all diagrams are computed from real definitions)
# ---------------------------------------------------------------------------
def s2(n: int) -> int:
    return n.bit_count()


def F(n: int) -> int:
    return n + s2(n)


def G(n: int) -> int:
    return max(F(y) for y in range(n + 1))


def S_map(x: int) -> int:
    return F(x) - 5 if x >= 0 else 5 - F(-1 - x)


def T_map(x: int) -> int:
    return S_map(x) + 1


def dstep(t: int, v: int) -> int:
    return v + s2(v) + 1 - s2(t)


def svg_wrap(w: int, h: int, inner: str, caption: str = "", label: str = "") -> str:
    cap_html = ""
    if caption:
        lbl = f'<span class="fig-lbl">{html.escape(label)}</span> ' if label else ""
        cap_html = f'<figcaption>{lbl}{caption}</figcaption>'
    return (
        f'<figure class="fig">'
        f'<svg viewBox="0 0 {w} {h}" width="100%" xmlns="http://www.w3.org/2000/svg" '
        f'style="max-width:{w}px;height:auto;display:block;margin:0 auto;">'
        f'{inner}</svg>{cap_html}</figure>'
    )


# ---------------------------------------------------------------------------
# SVG 1: Full proof architecture roadmap
# ---------------------------------------------------------------------------
def svg_architecture() -> str:
    w, h = 720, 260
    boxes = [
        # (x, y, bw, bh, title, sub, fill, stroke)
        (14, 18, 130, 56, "§1 바닥 엔진", "5단계 합류\n[-5,5] → {1}", TEAL_LIGHT, TEAL),
        (14, 100, 130, 56, "§2 언어·피벗", "G(x) 포락선\n항등식 (1)", INK_LIGHT, INK),
        (182, 18, 152, 56, "§§3–4 감소 비교", "장벽(Barrier)·계수 올리기\n17→24, 36→61, 132→157", INK_LIGHT, INK),
        (182, 100, 152, 56, "§5 증가 비교", "Z₃₆≤68, Z_H≤H³\n늦은 출발 한 박자 복귀", INK_LIGHT, INK),
        (182, 182, 152, 56, "§§6–8 대각선 제어", "k≥9 우선 · 예외(6,1,0) 배제\n4-블록 불변량 → 7B/8", INK_LIGHT, INK),
        (376, 18, 156, 70, "§§9–10 부호 재귀·압축", "초기 감속 (2^{K/8})\n두 구간 → 좁은 띠", AMBER_LIGHT, AMBER),
        (376, 108, 156, 56, "§11 기저 K₁=4096", "n=1930..1934: S,T,S,T,T\n→ y=4097 (t=2161)", TEAL_LIGHT, TEAL),
        (376, 182, 156, 56, "§12 정확 강하", "K=2^{D+1} 내부에\nP₀(D) 복사본 내장", TEAL_LIGHT, TEAL),
        (572, 60, 134, 72, "§13 세 구간 심기", "(c, c, c+1) 길이 A²\n정리 1 완결", "#DCEEEA", TEAL),
        (572, 166, 134, 56, "§14 정량 한계", "고정 drift b\nO_b(X loglog X/√log X)", "#F1F5F9", MUTED),
    ]
    arrows = [
        (144, 46, 182, 46, MUTED),
        (144, 128, 182, 128, MUTED),
        (144, 138, 182, 200, MUTED),
        (144, 118, 182, 58, MUTED),
        (144, 62, 376, 134, TEAL),
        (334, 46, 376, 46, MUTED),
        (334, 128, 376, 68, MUTED),
        (334, 210, 376, 76, MUTED),
        (334, 138, 376, 198, MUTED),
        (454, 88, 454, 108, AMBER),
        (454, 164, 454, 182, TEAL),
        (532, 54, 572, 84, TEAL),
        (532, 210, 572, 110, TEAL),
        (334, 198, 572, 96, MUTED),
        (639, 132, 639, 166, MUTED),
    ]
    parts = [
        '<defs>'
        f'<marker id="ar-m" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M0,1 L9,5 L0,9 z" fill="{MUTED}"/></marker>'
        f'<marker id="ar-t" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M0,1 L9,5 L0,9 z" fill="{TEAL}"/></marker>'
        f'<marker id="ar-a" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M0,1 L9,5 L0,9 z" fill="{AMBER}"/></marker>'
        '</defs>'
    ]
    for x1, y1, x2, y2, col in arrows:
        mk = "ar-t" if col == TEAL else ("ar-a" if col == AMBER else "ar-m")
        op = "0.85" if col != MUTED else "0.55"
        sw = "1.6" if col == TEAL else "1.2"
        parts.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{col}" stroke-width="{sw}" opacity="{op}" marker-end="url(#{mk})"/>')
    for x, y, bw, bh, title, sub, fill, stroke in boxes:
        parts.append(f'<rect x="{x}" y="{y}" width="{bw}" height="{bh}" rx="6" fill="{fill}" stroke="{stroke}" stroke-width="1.4"/>')
        parts.append(f'<text x="{x+bw/2}" y="{y+19}" text-anchor="middle" font-size="10.5" font-weight="700" fill="{INK}">{title}</text>')
        for li, line in enumerate(sub.split("\n")):
            parts.append(f'<text x="{x+bw/2}" y="{y+34+li*13}" text-anchor="middle" font-size="8.6" fill="{SLATE}">{line}</text>')
    # Loop-back hint for descent
    parts.append(f'<path d="M 376 226 C 352 226, 352 248, 454 248 C 546 248, 546 218, 532 218" fill="none" stroke="{TEAL}" stroke-width="1.1" stroke-dasharray="3 2"/>')
    parts.append(f'<text x="454" y="256" text-anchor="middle" font-size="7.8" fill="{TEAL}">P₀(K_r) ⇒ P₀(K_{{r+1}}), P₁(K_{{r+1}}) 귀납</text>')
    return svg_wrap(w, h, "\n".join(parts), "논증 전체의 의존 구조. §1의 11원소짜리 5단계 합류가 §11 기저를 닫고, §12의 자기 복사 강하가 타워 전체를 세운 뒤 §13에서 원본 궤도 F에 심어진다.", "그림 1.")


# ---------------------------------------------------------------------------
# SVG 2: Five-step identity collapse on I = [-5, 5]
# ---------------------------------------------------------------------------
def svg_five_step() -> str:
    w, h = 720, 278
    steps = [("시작", None), ("S", S_map), ("T", T_map), ("S", S_map), ("T", T_map), ("T", T_map)]
    cols_sets = [list(range(-5, 6))]
    for _, fn in steps[1:]:
        cols_sets.append(sorted(set(fn(x) for x in cols_sets[-1])))

    xs = [64, 186, 308, 430, 552, 668]
    def yy(val: int) -> float:
        return 42 + (5 - val) * 18.5

    parts = []
    # Subtle horizontal guides for I = [-5, 5]
    for v in range(-5, 6):
        y = yy(v)
        parts.append(f'<line x1="40" y1="{y}" x2="684" y2="{y}" stroke="#E2E8F0" stroke-width="0.7" stroke-dasharray="2 3"/>')
        parts.append(f'<text x="30" y="{y+3}" text-anchor="end" font-size="8.6" fill="{MUTED}">{v}</text>')

    # Highlight A = {-4, 3, 4} in column 2 and 4
    for v in (-4, 3, 4):
        parts.append(f'<rect x="{xs[2]-16}" y="{yy(v)-8.5}" width="32" height="17" rx="8" fill="{AMBER_LIGHT}" stroke="{AMBER}" stroke-width="0.9" opacity="0.8"/>')
        parts.append(f'<rect x="{xs[4]-16}" y="{yy(v)-8.5}" width="32" height="17" rx="8" fill="{AMBER_LIGHT}" stroke="{AMBER}" stroke-width="0.9" opacity="0.8"/>')

    # Edges
    for c in range(5):
        fn = steps[c + 1][1]
        for x in cols_sets[c]:
            y1, y2 = yy(x), yy(fn(x))
            col = TEAL if c == 4 else (AMBER if (c in (2, 3) and x in (-4, 3, 4)) else "#64748B")
            op = "0.85" if c >= 3 else "0.55"
            sw = "1.7" if c == 4 else "1.2"
            mx = (xs[c] + xs[c + 1]) / 2
            parts.append(f'<path d="M {xs[c]+8} {y1} C {mx} {y1}, {mx} {y2}, {xs[c+1]-8} {y2}" fill="none" stroke="{col}" stroke-width="{sw}" opacity="{op}"/>')

    # Nodes
    for c, sset in enumerate(cols_sets):
        label, _ = steps[c]
        hdr = label if c == 0 else f"→ {label}"
        parts.append(f'<text x="{xs[c]}" y="18" text-anchor="middle" font-size="10.2" font-weight="700" fill="{INK}">{hdr}</text>')
        parts.append(f'<text x="{xs[c]}" y="266" text-anchor="middle" font-size="9" font-weight="700" fill="{TEAL if len(sset)==1 else MUTED}">{len(sset)}개</text>')
        for v in sset:
            fill = TEAL if c == 5 else (AMBER if v in (-4, 3, 4) and c in (2, 4) else "#FFFFFF")
            stroke = TEAL if c == 5 else (AMBER if v in (-4, 3, 4) and c in (2, 4) else INK)
            tf = "#FFFFFF" if c == 5 else INK
            parts.append(f'<circle cx="{xs[c]}" cy="{yy(v)}" r="8.2" fill="{fill}" stroke="{stroke}" stroke-width="1.3"/>')
            parts.append(f'<text x="{xs[c]}" y="{yy(v)+3}" text-anchor="middle" font-size="8.4" font-weight="700" fill="{tf}">{v}</text>')

    # Legend note for A
    parts.append(f'<text x="360" y="250" text-anchor="middle" font-size="8.3" fill="{AMBER}">주황 강조: 집합 A = {{-4, 3, 4}} — (T∘S)²(I) ⊆ A 이고 T(A) = {{1}}</text>')
    return svg_wrap(w, h, "\n".join(parts), "I = [-5, 5] 위의 5단계 합성 T∘T∘S∘T∘S의 실제 상태 흐름(Python 계산). 11개 원소가 7 → 5 → 3 → 2 → 1로 접힌다.", "그림 2.")


# ---------------------------------------------------------------------------
# SVG 3: F(x) non-monotonicity vs G(x) envelope + missing values
# ---------------------------------------------------------------------------
def svg_F_vs_G() -> str:
    w, h = 720, 224
    pad_l, pad_r, pad_t, pad_b = 46, 20, 22, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    N = 23
    def xx(x: int) -> float: return pad_l + x * pw / N
    def yy(y: float) -> float: return pad_t + ph - y * ph / 28

    parts = []
    # Power-of-two vertical lines (pivots)
    for p in (4, 8, 16):
        parts.append(f'<line x1="{xx(p)}" y1="{pad_t}" x2="{xx(p)}" y2="{pad_t+ph}" stroke="{TEAL}" stroke-width="1" stroke-dasharray="3 3" opacity="0.6"/>')
        parts.append(f'<text x="{xx(p)}" y="{pad_t-6}" text-anchor="middle" font-size="8.4" fill="{TEAL}">2^{p.bit_length()-1}={p}</text>')
    for yv in (0, 5, 10, 15, 20, 25):
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv)}" x2="{pad_l+pw}" y2="{yy(yv)}" stroke="#E2E8F0" stroke-width="0.7"/>')
        parts.append(f'<text x="{pad_l-7}" y="{yy(yv)+3}" text-anchor="end" font-size="8.4" fill="{MUTED}">{yv}</text>')
    # Missing values band markers on y-axis
    for mv in (1, 4, 6, 13, 15, 18):
        parts.append(f'<line x1="{pad_l-3}" y1="{yy(mv)}" x2="{pad_l+pw}" y2="{yy(mv)}" stroke="{ROSE}" stroke-width="0.55" opacity="0.32"/>')
        parts.append(f'<circle cx="{pad_l-3}" cy="{yy(mv)}" r="2" fill="{ROSE}"/>')

    # G(x) step polyline
    gpts = []
    for x in range(N + 1):
        gx = G(x)
        if x > 0:
            gpts.append(f"{xx(x):.1f},{yy(G(x-1)):.1f}")
        gpts.append(f"{xx(x):.1f},{yy(gx):.1f}")
    parts.append(f'<polyline points="{" ".join(gpts)}" fill="none" stroke="{TEAL}" stroke-width="2.1"/>')

    # F(x) polyline + dots
    fpts = " ".join(f"{xx(x):.1f},{yy(F(x)):.1f}" for x in range(N + 1))
    parts.append(f'<polyline points="{fpts}" fill="none" stroke="{INK}" stroke-width="1.2" opacity="0.7"/>')
    for x in range(N + 1):
        col = ROSE if (x > 0 and F(x) < F(x - 1)) else INK
        parts.append(f'<circle cx="{xx(x):.1f}" cy="{yy(F(x)):.1f}" r="2.8" fill="{col}"/>')
        if x % 2 == 0 or x in (7, 15):
            parts.append(f'<text x="{xx(x):.1f}" y="{pad_t+ph+13}" text-anchor="middle" font-size="8" fill="{MUTED}">{x}</text>')

    # Callout for F(7)=10 > 9=F(8)
    parts.append(f'<line x1="{xx(7)}" y1="{yy(10)}" x2="{xx(8)}" y2="{yy(9)}" stroke="{ROSE}" stroke-width="2.0"/>')
    parts.append(f'<text x="{xx(8)+4}" y="{yy(9)+11}" font-size="8.2" fill="{ROSE}" font-weight="700">F(7)=10 &gt; 9=F(8)</text>')
    # Legend
    parts.append(f'<line x1="510" y1="36" x2="530" y2="36" stroke="{TEAL}" stroke-width="2.1"/><text x="535" y="39" font-size="8.8" fill="{INK}">G(x) 단조 포락선</text>')
    parts.append(f'<line x1="510" y1="50" x2="530" y2="50" stroke="{INK}" stroke-width="1.3"/><text x="535" y="53" font-size="8.8" fill="{INK}">F(x) = x + s(x)</text>')
    parts.append(f'<line x1="510" y1="64" x2="530" y2="64" stroke="{ROSE}" stroke-width="0.9"/><text x="535" y="67" font-size="8.8" fill="{ROSE}">누락값: 1, 4, 6, 13, 15, 18</text>')
    return svg_wrap(w, h, "\n".join(parts), "F(x)는 2의 거듭제곱마다 뚝 떨어져 단조롭지 않지만, 누적 최댓값 G(x)는 계단식으로 단조 비감소한다. 붉은 수평선은 F의 치역에서 빠진 값들(§1, §7, §8의 핵심 무기).", "그림 3.")


# ---------------------------------------------------------------------------
# SVG 4: Reverse comparison R_0(17) <= 24 with barrier B = 18
# ---------------------------------------------------------------------------
def svg_barrier_R0() -> str:
    # Run reverse process at H=17, b=0 for i=31,30,...,0 (depth 5)
    vals = [17]
    x = 17
    clocks = [32]
    for i in range(31, -1, -1):
        x = max(17, G(x) - s2(i))
        vals.append(x)
        clocks.append(i)

    w, h = 720, 200
    pad_l, pad_r, pad_t, pad_b = 46, 20, 22, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    def xx(idx: int) -> float: return pad_l + idx * pw / (len(vals) - 1)
    def yy(y: float) -> float: return pad_t + ph - (y - 15) * ph / 11

    parts = []
    # Highlight last block q=0 (i = 3,2,1,0 => idx 29..32)
    parts.append(f'<rect x="{xx(28.5)}" y="{pad_t}" width="{xx(32)-xx(28.5)}" height="{ph}" fill="{AMBER_LIGHT}" opacity="0.75"/>')
    parts.append(f'<text x="{(xx(28.5)+xx(32))/2}" y="{pad_t+12}" text-anchor="middle" font-size="8.4" font-weight="700" fill="{AMBER}">마지막 블록 q=0</text>')

    # Horizontal lines for H=17, B=18, peak=24
    for yv, col, lbl in [(17, MUTED, "바닥 H=17"), (18, TEAL, "장벽 B=18"), (24, ROSE, "상한 24")]:
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv)}" x2="{pad_l+pw}" y2="{yy(yv)}" stroke="{col}" stroke-width="1" stroke-dasharray="3 3"/>')
        parts.append(f'<text x="{pad_l-6}" y="{yy(yv)+3}" text-anchor="end" font-size="8.2" fill="{col}">{yv}</text>')
        parts.append(f'<text x="{pad_l+6}" y="{yy(yv)-4}" font-size="7.8" fill="{col}">{lbl}</text>')

    # Block boundaries (every 4 clocks)
    for idx in range(4, 33, 4):
        parts.append(f'<line x1="{xx(idx)}" y1="{pad_t}" x2="{xx(idx)}" y2="{pad_t+ph}" stroke="#E2E8F0" stroke-width="0.8"/>')

    pts = " ".join(f"{xx(i):.1f},{yy(v):.1f}" for i, v in enumerate(vals))
    parts.append(f'<polyline points="{pts}" fill="none" stroke="{INK}" stroke-width="2.0"/>')
    for i, v in enumerate(vals):
        col = AMBER if i >= 29 else INK
        parts.append(f'<circle cx="{xx(i):.1f}" cy="{yy(v):.1f}" r="2.7" fill="{col}"/>')
        if i % 4 == 0:
            parts.append(f'<text x="{xx(i):.1f}" y="{pad_t+ph+13}" text-anchor="middle" font-size="8" fill="{MUTED}">i={clocks[i]}</text>')
    parts.append(f'<text x="{xx(32)-4}" y="{yy(vals[-1])-7}" text-anchor="end" font-size="8.4" font-weight="700" fill="{AMBER}">최종 {vals[-1]} ≤ 24</text>')
    return svg_wrap(w, h, "\n".join(parts), "R₀(17)의 깊이 5 실행(클럭 i = 31 → 0). q > 0인 앞의 모든 4-블록에서는 장벽 B = 18이 완벽히 버티고, 오직 마지막 블록 q = 0에서만 24 이하로 올라간다.", "그림 4.")


# ---------------------------------------------------------------------------
# SVG 5: Forward process Z_36(i) on i = 0..512
# ---------------------------------------------------------------------------
def svg_forward_Z36() -> str:
    z = 36
    vals = [z]
    for i in range(512):
        z = max(36, G(z) - s2(i))
        vals.append(z)
    peak = max(vals)
    end = vals[-1]

    w, h = 720, 200
    pad_l, pad_r, pad_t, pad_b = 46, 20, 22, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    def xx(i: int) -> float: return pad_l + i * pw / 512
    def yy(y: float) -> float: return pad_t + ph - (y - 32) * ph / 40

    parts = []
    # Highlight final 16 contraction steps
    parts.append(f'<rect x="{xx(496)}" y="{pad_t}" width="{xx(512)-xx(496)}" height="{ph}" fill="{TEAL_LIGHT}" opacity="0.85"/>')
    parts.append(f'<text x="{xx(496)-4}" y="{pad_t+12}" text-anchor="end" font-size="8" font-weight="700" fill="{TEAL}">마지막 16스텝 수축</text>')

    for yv, col, lbl in [(36, TEAL, "바닥 36"), (66, AMBER, "P+2=66"), (68, ROSE, "상한 68")]:
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv)}" x2="{pad_l+pw}" y2="{yy(yv)}" stroke="{col}" stroke-width="0.95" stroke-dasharray="3 3"/>')
        parts.append(f'<text x="{pad_l-6}" y="{yy(yv)+3}" text-anchor="end" font-size="8.2" fill="{col}">{yv}</text>')
    for i in range(0, 513, 64):
        parts.append(f'<line x1="{xx(i)}" y1="{pad_t}" x2="{xx(i)}" y2="{pad_t+ph}" stroke="#F1F5F9" stroke-width="0.8"/>')
        parts.append(f'<text x="{xx(i)}" y="{pad_t+ph+13}" text-anchor="middle" font-size="8" fill="{MUTED}">{i}</text>')

    pts = " ".join(f"{xx(i):.1f},{yy(v):.1f}" for i, v in enumerate(vals))
    parts.append(f'<polyline points="{pts}" fill="none" stroke="{INK}" stroke-width="1.35"/>')
    parts.append(f'<circle cx="{xx(512)}" cy="{yy(end)}" r="3.4" fill="{TEAL}"/>')
    parts.append(f'<text x="{xx(512)-6}" y="{yy(end)-8}" text-anchor="end" font-size="8.2" font-weight="700" fill="{TEAL}">Z₃₆(512)={end}</text>')
    parts.append(f'<text x="{pad_l+8}" y="{yy(68)-5}" font-size="8.1" fill="{ROSE}">실측 최댓값 {peak} ≤ 68</text>')
    return svg_wrap(w, h, "\n".join(parts), "증가 클럭 비교 Z₃₆(i) (i = 0 → 512, Python 계산). P = 64 중간 장벽이 전 구간을 68 아래로 누르고, 마지막 16스텝(i = 496..511)의 높은 비용이 512에서 정확히 36으로 복귀시킨다.", "그림 5.")


# ---------------------------------------------------------------------------
# SVG 6: Carry geometry around C = P * 2^k
# ---------------------------------------------------------------------------
def svg_carry_geom() -> str:
    w, h = 720, 178
    parts = [
        '<defs>'
        f'<marker id="c-ar" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M0,1 L9,5 L0,9 z" fill="{INK}"/></marker>'
        '</defs>',
        # Two blocks [C-2^k, C) and [C, C+2^k)
        f'<rect x="50" y="70" width="290" height="36" fill="{INK_LIGHT}" stroke="{INK}" stroke-width="1.2"/>',
        f'<rect x="340" y="70" width="290" height="36" fill="{TEAL_LIGHT}" stroke="{TEAL}" stroke-width="1.2"/>',
        # Priority zone u <= k+16 on left of C
        f'<rect x="260" y="70" width="80" height="36" fill="{AMBER_LIGHT}" stroke="{AMBER}" stroke-width="1.3"/>',
        f'<text x="300" y="92" text-anchor="middle" font-size="8.4" font-weight="700" fill="{AMBER}">우선 구간</text>',
        f'<text x="300" y="122" text-anchor="middle" font-size="8" fill="{AMBER}">u ≤ k+16</text>',
        # Recovery window C..C+5
        f'<rect x="340" y="70" width="44" height="36" fill="#DCEEEA" stroke="{TEAL}" stroke-width="1.3"/>',
        f'<text x="362" y="122" text-anchor="middle" font-size="8" fill="{TEAL}">C..C+5</text>',
        # Vertical boundary C
        f'<line x1="340" y1="24" x2="340" y2="144" stroke="{ROSE}" stroke-width="1.8"/>',
        f'<text x="340" y="18" text-anchor="middle" font-size="10" font-weight="700" fill="{ROSE}">경계 C = P·2^k (s(P) = s(P-1)+1)</text>',
        # Endpoint labels
        f'<text x="50" y="122" text-anchor="middle" font-size="8.2" fill="{MUTED}">C − 2^k</text>',
        f'<text x="630" y="122" text-anchor="middle" font-size="8.2" fill="{MUTED}">C + 2^k</text>',
        # Position i and v_i arrows
        f'<circle cx="288" cy="88" r="4" fill="{INK}"/>',
        f'<text x="288" y="61" text-anchor="middle" font-size="8.5" font-weight="700" fill="{INK}">i = C − u</text>',
        f'<circle cx="430" cy="88" r="4" fill="{TEAL}"/>',
        f'<text x="430" y="61" text-anchor="middle" font-size="8.5" font-weight="700" fill="{TEAL}">v_i = C + z</text>',
        f'<path d="M 288 82 Q 359 24 430 82" fill="none" stroke="{INK}" stroke-width="1.3" stroke-dasharray="4 3" marker-end="url(#c-ar)"/>',
        f'<text x="359" y="42" text-anchor="middle" font-size="8.2" fill="{INK}">최상위 불일치 비트 k</text>',
        # Equations below
        f'<text x="160" y="152" text-anchor="middle" font-size="8.4" fill="{INK}">왼쪽: r′ = k−2−s(u−1)−F(z) (cliff) / F(r−1)−s(u−1) (below)</text>',
        f'<text x="500" y="152" text-anchor="middle" font-size="8.4" fill="{TEAL}">오른쪽: C+1, C+2, 또는 (0,0,1,2−k)로 C+5 내 복귀</text>',
    ]
    return svg_wrap(w, h, "\n".join(parts), "이진 자리올림 경계 C = P·2^k 주변의 두 블록 구조(§6–7). 거리 r_i = C − v_i를 잡으면 k ≥ 9 우선 규칙이 중간 흔들림을 건너뛰고 C+5 이내에 체크포인트를 회복한다.", "그림 6.")


# ---------------------------------------------------------------------------
# SVG 7: Unique small-carry exception (6, 1, 0) backward preimage tree
# ---------------------------------------------------------------------------
def svg_exception_tree() -> str:
    # Compute exact backward preimages in [0, 128)
    layers = [(64, [60])]
    tgt = {60}
    for t in range(63, 55, -1):
        pre = sorted(v for v in range(128) if dstep(t, v) in tgt)
        layers.append((t, pre))
        tgt = set(pre)
    layers.reverse()  # 56 -> 64

    w, h = 720, 186
    xs = [56 + i * 76 for i in range(len(layers))]
    val_map = {60: 150, 64: 128, 66: 106, 67: 84, 68: 62, 69: 40}
    parts = []
    # Draw edges forward (from t to t+1)
    for i in range(len(layers) - 1):
        t, cur = layers[i]
        t_next, nxt = layers[i + 1]
        for v in cur:
            nv = dstep(t, v)
            if nv in nxt:
                parts.append(f'<line x1="{xs[i]+12}" y1="{val_map[v]}" x2="{xs[i+1]-12}" y2="{val_map[nv]}" stroke="{TEAL}" stroke-width="1.5" opacity="0.8"/>')

    # Column labels & nodes
    for i, (t, cur) in enumerate(layers):
        sc = f"s={s2(t)}" if t < 64 else "예외 출력"
        parts.append(f'<text x="{xs[i]}" y="20" text-anchor="middle" font-size="9.5" font-weight="700" fill="{INK}">t = {t}</text>')
        parts.append(f'<text x="{xs[i]}" y="172" text-anchor="middle" font-size="8" fill="{MUTED}">{sc}</text>')
        if not cur:
            parts.append(f'<rect x="{xs[i]-16}" y="70" width="32" height="32" rx="16" fill="{ROSE_LIGHT}" stroke="{ROSE}" stroke-width="1.8" stroke-dasharray="3 2"/>')
            parts.append(f'<text x="{xs[i]}" y="90" text-anchor="middle" font-size="13" font-weight="700" fill="{ROSE}">∅</text>')
            parts.append(f'<text x="{xs[i]}" y="118" text-anchor="middle" font-size="7.8" fill="{ROSE}">f=7 불가</text>')
        else:
            for v in cur:
                fill = ROSE_LIGHT if (t == 64 and v == 60) else ("#FFFFFF" if t < 63 else AMBER_LIGHT)
                stroke = ROSE if (t == 64 and v == 60) else (AMBER if t == 63 else TEAL)
                parts.append(f'<rect x="{xs[i]-13}" y="{val_map[v]-10}" width="26" height="20" rx="5" fill="{fill}" stroke="{stroke}" stroke-width="1.3"/>')
                parts.append(f'<text x="{xs[i]}" y="{val_map[v]+3.5}" text-anchor="middle" font-size="8.8" font-weight="700" fill="{INK}">{v}</text>')
    # Escape arrow note
    parts.append(f'<line x1="{xs[1]}" y1="28" x2="{xs[7]}" y2="28" stroke="{AMBER}" stroke-width="1" stroke-dasharray="3 2"/>')
    parts.append(f'<text x="{(xs[1]+xs[7])/2}" y="11" text-anchor="middle" font-size="7.8" fill="{AMBER}">모두 [D+60, D+69] 안 → e ∈ [C−8, C−2]에서 반드시 블록 외부 탈출</text>')
    return svg_wrap(w, h, "\n".join(parts), "유일한 예외 상태 (k, u, z) = (6, 1, 0)의 [0, 128) 역추적 사슬(Python 계산). t = 64의 60에서 출발해 8걸음 거슬러 오면 t = 56에서 원상이 완전히 텅 빈다(∅).", "그림 7.")


# ---------------------------------------------------------------------------
# SVG 8: Four-block invariant curves (a = 0..4)
# ---------------------------------------------------------------------------
def svg_four_block() -> str:
    w, h = 720, 206
    pad_l, pad_r, pad_t, pad_b = 46, 130, 24, 34
    pw, ph = w - pad_l - pad_r, h - pad_t - pad_b
    def xx(t: int) -> float: return pad_l + t * pw / 4
    def yy(y: float) -> float: return pad_t + ph - (y - 6) * ph / 14

    parts = []
    for yv, col, lbl in [(13, TEAL, "13 (a=0 입장 / a≥2 퇴장)"), (17, ROSE, "17 (a≥1 입장 / a=0,1 퇴장)")]:
        parts.append(f'<line x1="{pad_l}" y1="{yy(yv)}" x2="{pad_l+pw}" y2="{yy(yv)}" stroke="{col}" stroke-width="1.05" stroke-dasharray="4 3"/>')
        parts.append(f'<text x="{pad_l-6}" y="{yy(yv)+3}" text-anchor="end" font-size="8.4" fill="{col}" font-weight="700">{yv}</text>')
    for t in range(5):
        parts.append(f'<line x1="{xx(t)}" y1="{pad_t}" x2="{xx(t)}" y2="{pad_t+ph}" stroke="#E2E8F0" stroke-width="0.8"/>')
        parts.append(f'<text x="{xx(t)}" y="{pad_t+ph+14}" text-anchor="middle" font-size="8.6" fill="{MUTED}">t = {t}</text>')

    styles = [
        (0, AMBER, "a=0 (q=2ʳ): 13 → 17", "2.3"),
        (1, ROSE, "a=1: 17 → 17", "2.0"),
        (2, TEAL, "a=2: 17 → 13", "2.2"),
        (3, INK, "a=3: 17 → 9", "1.5"),
        (4, "#64748B", "a=4: 17 → 8", "1.3"),
    ]
    for a, col, lbl, sw in styles:
        init_max = 13 if a == 0 else 17
        cur = set(range(-1, init_max + 1))
        ys = [init_max]
        for t in range(4):
            nxt = set()
            for x in cur:
                nxt.add(F(x) - a - s2(t) if x >= 0 else 12 - a - s2(t))
            ys.append(max(nxt))
            cur = {y for y in nxt if y >= -1} | ({-1} if any(y < 0 for y in nxt) else set())
        pts = " ".join(f"{xx(t):.1f},{yy(ys[t]):.1f}" for t in range(5))
        parts.append(f'<polyline points="{pts}" fill="none" stroke="{col}" stroke-width="{sw}"/>')
        for t in range(5):
            parts.append(f'<circle cx="{xx(t):.1f}" cy="{yy(ys[t]):.1f}" r="3" fill="{col}"/>')
            if a in (0, 2):
                off = -8 if a == 0 else 11
                parts.append(f'<text x="{xx(t):.1f}" y="{yy(ys[t])+off:.1f}" text-anchor="middle" font-size="7.8" font-weight="700" fill="{col}">{ys[t]}</text>')
        ly = 42 + a * 26
        parts.append(f'<line x1="{pad_l+pw+14}" y1="{ly}" x2="{pad_l+pw+32}" y2="{ly}" stroke="{col}" stroke-width="{sw}"/>')
        parts.append(f'<text x="{pad_l+pw+37}" y="{ly+3}" font-size="8.2" fill="{INK}">{lbl}</text>')

    return svg_wrap(w, h, "\n".join(parts), "§8의 4-블록 불변량 최댓값 추적(Python 전수 계산). a=0(q=2ʳ)은 13으로 들어가 17까지 커지지만, 직전 q−1=2ʳ−1은 항상 s(q−1)≥3(a≥2)이라 13 이하를 넘겨준다.", "그림 8.")


# ---------------------------------------------------------------------------
# SVG 9: Base K_1 = 4096 timeline
# ---------------------------------------------------------------------------
def svg_base_timeline() -> str:
    w, h = 720, 148
    parts = [
        f'<line x1="36" y1="68" x2="684" y2="68" stroke="{INK}" stroke-width="2.2"/>',
    ]
    nodes = [
        (56, "t = 2^{2048}", "초기 입력\n[-(8K)¹⁰, 20K]", INK),
        (178, "t = 3K..2K", "첫 구간\nv ≤ 2061", INK),
        (300, "t = 2K..K", "둘째 구간\nb ≤ 2025 < 2048", AMBER),
        (422, "n = 1792..1919", "아래 압축\nw: 68 → ≤8", TEAL),
        (542, "n = 1920..1929", "위 압축\n|z₁₉₃₀| ≤ 5", TEAL),
        (658, "n = 1930..1935", "S,T,S,T,T\ny = 4097 (t=2161)", ROSE),
    ]
    for x, top, bot, col in nodes:
        parts.append(f'<circle cx="{x}" cy="68" r="6.5" fill="{col}" stroke="#FFFFFF" stroke-width="1.5"/>')
        parts.append(f'<text x="{x}" y="52" text-anchor="middle" font-size="8.6" font-weight="700" fill="{col}">{top}</text>')
        for li, line in enumerate(bot.split("\n")):
            parts.append(f'<text x="{x}" y="{90+li*14}" text-anchor="middle" font-size="8" fill="{SLATE}">{line}</text>')
    parts.append(f'<text x="360" y="22" text-anchor="middle" font-size="9.6" font-weight="700" fill="{INK}">기저 스케일 K₁ = 4096 (k = 12) 합류 타임라인 (§§9–11)</text>')
    parts.append(f'<text x="360" y="136" text-anchor="middle" font-size="7.8" fill="{MUTED}">t = K − n (세 번째 구간). 모든 궤도가 단 하나의 값 y = 4097에서 만나며, 이후 업데이트는 e가 고정돼 있으므로 끝까지 일치한다.</text>')
    return svg_wrap(w, h, "\n".join(parts), "기저 P₀(4096), P₁(4096)의 전 구간 타임라인. 시간 역방향으로 압축되다가 마지막 5스텝(6, 7, 6, 7, 7)에서 한 점으로 붕괴한다.", "그림 9.")


# ---------------------------------------------------------------------------
# SVG 10: Three-interval embedding (c, c, c+1)
# ---------------------------------------------------------------------------
def svg_three_intervals() -> str:
    w, h = 720, 184
    parts = [
        '<defs>'
        f'<marker id="e-ar" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M0,1 L9,5 L0,9 z" fill="{TEAL}"/></marker>'
        '</defs>',
        # Start interval [1, N]
        f'<rect x="20" y="54" width="90" height="66" rx="5" fill="#F1F5F9" stroke="{MUTED}" stroke-width="1.2"/>',
        f'<text x="65" y="83" text-anchor="middle" font-size="9.5" font-weight="700" fill="{INK}">[1, N]</text>',
        f'<text x="65" y="99" text-anchor="middle" font-size="8" fill="{MUTED}">출발점 전체</text>',
        # Interval 1
        f'<rect x="140" y="42" width="146" height="90" rx="5" fill="{INK_LIGHT}" stroke="{INK}" stroke-width="1.4"/>',
        f'<text x="213" y="62" text-anchor="middle" font-size="9.8" font-weight="700" fill="{INK}">구간 1 (접두 4a+1)</text>',
        f'<text x="213" y="79" text-anchor="middle" font-size="8.6" fill="{SLATE}">자릿수 합 = c → T_c</text>',
        f'<text x="213" y="96" text-anchor="middle" font-size="8" fill="{MUTED}">길이 A² = 2^{{2h}}</text>',
        f'<text x="213" y="114" text-anchor="middle" font-size="7.9" fill="{INK}">재표기 ≤1회, cap 7A/8</text>',
        # Interval 2
        f'<rect x="304" y="42" width="146" height="90" rx="5" fill="{INK_LIGHT}" stroke="{INK}" stroke-width="1.4"/>',
        f'<text x="377" y="62" text-anchor="middle" font-size="9.8" font-weight="700" fill="{INK}">구간 2 (접두 4a+2)</text>',
        f'<text x="377" y="79" text-anchor="middle" font-size="8.6" fill="{SLATE}">자릿수 합 = c → T_c</text>',
        f'<text x="377" y="96" text-anchor="middle" font-size="8" fill="{MUTED}">작은 출발 ≤행3 음수 진입</text>',
        f'<text x="377" y="114" text-anchor="middle" font-size="7.9" fill="{INK}">늦은 재표기 → 띠 진입</text>',
        # Narrow band bar
        f'<rect x="456" y="58" width="22" height="58" rx="3" fill="{AMBER_LIGHT}" stroke="{AMBER}" stroke-width="1.4"/>',
        f'<text x="467" y="48" text-anchor="middle" font-size="8" font-weight="700" fill="{AMBER}">띠</text>',
        f'<text x="467" y="130" text-anchor="middle" font-size="7.5" fill="{AMBER}">[-h-1, h+1.8k]</text>',
        # Interval 3
        f'<rect x="484" y="42" width="154" height="90" rx="5" fill="{TEAL_LIGHT}" stroke="{TEAL}" stroke-width="1.6"/>',
        f'<text x="561" y="62" text-anchor="middle" font-size="9.8" font-weight="700" fill="{TEAL}">구간 3 (접두 4a+3)</text>',
        f'<text x="561" y="79" text-anchor="middle" font-size="8.6" fill="{INK}">자릿수 합 = c+1 → T_{{c+1}}</text>',
        f'<text x="561" y="96" text-anchor="middle" font-size="8" fill="{SLATE}">정확히 부호 재귀</text>',
        f'<text x="561" y="114" text-anchor="middle" font-size="8.1" font-weight="700" fill="{TEAL}">K = h, e = 1 ⇒ P₁(h)</text>',
        # Common point
        f'<circle cx="678" cy="87" r="14" fill="{TEAL}"/>',
        f'<text x="678" y="91" text-anchor="middle" font-size="10.5" font-weight="700" fill="#FFFFFF">p*</text>',
        f'<text x="678" y="116" text-anchor="middle" font-size="7.8" fill="{TEAL}">단일 공통점</text>',
        # Connectors
        f'<line x1="110" y1="87" x2="138" y2="87" stroke="{TEAL}" stroke-width="1.6" marker-end="url(#e-ar)"/>',
        f'<line x1="286" y1="87" x2="302" y2="87" stroke="{TEAL}" stroke-width="1.6" marker-end="url(#e-ar)"/>',
        f'<line x1="450" y1="87" x2="455" y2="87" stroke="{TEAL}" stroke-width="1.6"/>',
        f'<line x1="478" y1="87" x2="483" y2="87" stroke="{TEAL}" stroke-width="1.6"/>',
        f'<line x1="638" y1="87" x2="663" y2="87" stroke="{TEAL}" stroke-width="1.8" marker-end="url(#e-ar)"/>',
        # Bottom boundary labels
        f'<text x="140" y="158" text-anchor="middle" font-size="8" fill="{MUTED}">N</text>',
        f'<text x="295" y="158" text-anchor="middle" font-size="8" fill="{MUTED}">N + A²</text>',
        f'<text x="467" y="158" text-anchor="middle" font-size="8" fill="{MUTED}">N + 2A²</text>',
        f'<text x="638" y="158" text-anchor="middle" font-size="8" fill="{MUTED}">N + 3A²</text>',
        f'<text x="390" y="176" text-anchor="middle" font-size="8" fill="{INK}">h = K_r (r ≥ 4), A = 2^h, c = A − h − 1, a = 2^{{c−1}} − 1, N = (4a+1)A²</text>',
    ]
    return svg_wrap(w, h, "\n".join(parts), "원본 F-궤도에 심어 놓은 세 연속 구간(§13). 앞 두 구간(c, c)이 모든 출발점을 좁은 띠로 압축하고, 세 번째 구간(c+1)이 P₁(h)를 통해 단일 공통점 p*로 합류시킨다.", "그림 10.")


# ---------------------------------------------------------------------------
# SVG 11: Revision evolution + C(b) doubling cycles chart
# ---------------------------------------------------------------------------
def svg_evolution_and_bases() -> str:
    w, h = 720, 174
    parts = []
    # Left panel: Revision transition counts
    parts.append(f'<text x="175" y="20" text-anchor="middle" font-size="9.6" font-weight="700" fill="{INK}">개정별 유한 전이 수 축소 (§15)</text>')
    bars = [
        ("1차 개정 (K₀=64)", 2547, AMBER, "2,547"),
        ("2차 개정 (K₀=2¹⁴)", 118, INK, "118"),
        ("현행 round 3 (K₀=2¹²)", 0, TEAL, "표 0 (논증+커널)"),
    ]
    for i, (lbl, val, col, vtxt) in enumerate(bars):
        y = 44 + i * 38
        bw = max(4, val * 185 / 2547)
        parts.append(f'<text x="128" y="{y+14}" text-anchor="end" font-size="8.2" fill="{SLATE}">{lbl}</text>')
        parts.append(f'<rect x="136" y="{y}" width="{bw:.1f}" height="20" rx="3" fill="{col}"/>')
        parts.append(f'<text x="{136+bw+6:.1f}" y="{y+14}" font-size="8.3" font-weight="700" fill="{col}">{vtxt}</text>')
    parts.append(f'<text x="175" y="160" text-anchor="middle" font-size="7.6" fill="{MUTED}">*원문(K₀=1024)은 함수표 5개 + 12,289개 상태 전파</text>')

    # Divider
    parts.append(f'<line x1="358" y1="16" x2="358" y2="160" stroke="#E2E8F0" stroke-width="1"/>')

    # Right panel: C(b) lower bound on river classes
    parts.append(f'<text x="538" y="20" text-anchor="middle" font-size="9.6" font-weight="700" fill="{INK}">진법 b별 최소 강 개수 C(b) (§16)</text>')
    cb = [(2,1),(3,1),(4,2),(5,1),(6,2),(7,2),(8,3),(9,1),(10,3),(16,5)]
    for i, (b, c) in enumerate(cb):
        x = 382 + i * 32
        bh = c * 18
        col = TEAL if c == 1 else (INK if c <= 3 else ROSE)
        parts.append(f'<rect x="{x}" y="{134-bh}" width="22" height="{bh}" rx="3" fill="{col}"/>')
        parts.append(f'<text x="{x+11}" y="{134-bh-4}" text-anchor="middle" font-size="8.2" font-weight="700" fill="{col}">{c}</text>')
        parts.append(f'<text x="{x+11}" y="148" text-anchor="middle" font-size="8" fill="{SLATE}">{b}</text>')
    parts.append(f'<text x="538" y="164" text-anchor="middle" font-size="7.6" fill="{TEAL}">C(b) = 1 가능 진법: b = 2ᵃ + 1 (2, 3, 5, 9, …)</text>')
    return svg_wrap(w, h, "\n".join(parts), "왼쪽: round 1→2→3에서 유한 전이 수가 극적으로 사라진 과정(논문 §15.1 표 합계). 오른쪽: 진법 b별 2배 순환 개수 C(b) — 보편 합류는 b = 2ᵃ+1에서만 가능하다.", "그림 11.")


# ---------------------------------------------------------------------------
# SVG 0.4 (new): Diagonal recurrence (diag) orbits plotted as v_i - i
# ---------------------------------------------------------------------------
def svg_diag_orbits() -> str:
    w, h = 720, 210
    parts = []

    def make_panel(x0, y0, pw, ph, i_min, i_max, d_min, d_max, title, series):
        def xx(i): return x0 + (i - i_min) * pw / (i_max - i_min)
        def yy(d): return y0 + ph - (d - d_min) * ph / (d_max - d_min)

        # Zero line (the diagonal v_i = i)
        if d_min < 0 < d_max:
            parts.append(f'<rect x="{x0}" y="{yy(0)}" width="{pw}" height="{y0+ph-yy(0)}" fill="{ROSE_LIGHT}" opacity="0.55"/>')
        parts.append(f'<line x1="{x0}" y1="{yy(0)}" x2="{x0+pw}" y2="{yy(0)}" stroke="{TEAL}" stroke-width="1.3" stroke-dasharray="4 3"/>')
        parts.append(f'<text x="{x0+pw-4}" y="{yy(0)-4}" text-anchor="end" font-size="7.3" font-weight="700" fill="{TEAL}">대각선 v_i = i (높이 0)</text>')

        # Frame & title
        parts.append(f'<rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="none" stroke="{BORDER}" stroke-width="0.9"/>')
        parts.append(f'<text x="{x0+pw/2}" y="{y0-7}" text-anchor="middle" font-size="9.1" font-weight="700" fill="{INK}">{title}</text>')

        # Axis ticks
        step_x = 2 if (i_max - i_min) >= 10 else 1
        for i in range(i_min, i_max + 1, step_x):
            parts.append(f'<text x="{xx(i):.1f}" y="{y0+ph+12}" text-anchor="middle" font-size="7.4" fill="{MUTED}">{i}</text>')
        for d in range(d_min, d_max + 1):
            if d in (d_min, 0, d_max) or (d_max - d_min <= 18 and d % 4 == 0):
                parts.append(f'<line x1="{x0}" y1="{yy(d):.1f}" x2="{x0+pw}" y2="{yy(d):.1f}" stroke="#E2E8F0" stroke-width="0.55"/>')
                parts.append(f'<text x="{x0-5}" y="{yy(d)+2.7:.1f}" text-anchor="end" font-size="7.4" fill="{MUTED}">{d:+d}</text>')

        # Curves
        for i0, v0, col, sw, lbl, mark_idx in series:
            pts = []
            v = v0
            for i in range(i0, i_max + 1):
                pts.append((i, v - i, v))
                v = dstep(i, v)
            poly = " ".join(f"{xx(i):.1f},{yy(d):.1f}" for i, d, _ in pts)
            parts.append(f'<polyline points="{poly}" fill="none" stroke="{col}" stroke-width="{sw}"/>')
            for i, d, vv in pts:
                fill = ROSE if d < 0 else col
                r = 3.3 if (mark_idx is not None and i in mark_idx) else 2.2
                parts.append(f'<circle cx="{xx(i):.1f}" cy="{yy(d):.1f}" r="{r}" fill="{fill}"/>')
                if mark_idx is not None and i in mark_idx:
                    dy = 11 if d < 0 else -7
                    anchor = "end" if i == i_max else ("start" if i == i_min else "middle")
                    parts.append(f'<text x="{xx(i):.1f}" y="{yy(d)+dy:.1f}" text-anchor="{anchor}" font-size="7.2" font-weight="700" fill="{fill}">v={vv}</text>')

    # Left panel: small orbits (0,1) and (1,2) vs diagonal 0
    make_panel(
        42, 26, 300, 148, 0, 11, -3, 14,
        "① 작은 출발: (0,1) vs (1,2) 체크포인트 붕괴·회복",
        [
            (0, 1, INK, "1.6", "v₀=1", {11}),
            (1, 2, AMBER, "2.0", "v₁=2", {5, 8, 9}),
        ],
    )
    parts.append(f'<rect x="50" y="34" width="110" height="32" rx="3" fill="#FFFFFF" stroke="{BORDER}" stroke-width="0.6" opacity="0.9"/>')
    parts.append(f'<line x1="56" y1="44" x2="72" y2="44" stroke="{INK}" stroke-width="1.6"/><text x="76" y="47" font-size="7.4" fill="{INK}">v₀=1 (계속 상승)</text>')
    parts.append(f'<line x1="56" y1="57" x2="72" y2="57" stroke="{AMBER}" stroke-width="2.0"/><text x="76" y="60" font-size="7.4" fill="{AMBER}">v₁=2 (i=8서 잠시 -1)</text>')

    # Right panel: (57, 69) collapse to (64, 60)
    make_panel(
        398, 26, 300, 148, 57, 67, -6, 15,
        "② 여유 12의 위험: (57, 69) → (64, 60) 급락 (§7 예외)",
        [
            (57, 69, ROSE, "2.1", "(57,69)", {57, 63, 64}),
        ],
    )
    parts.append(f'<text x="548" y="198" text-anchor="middle" font-size="7.5" fill="{MUTED}">클럭 i (63 = 111111₂에서 비용 s(63) = 6!)</text>')
    parts.append(f'<text x="192" y="198" text-anchor="middle" font-size="7.5" fill="{MUTED}">클럭 i (세로축: 대각선과의 차이 v_i − i)</text>')
    return svg_wrap(w, h, "\n".join(parts), "대각선 재귀 (diag) v_{i+1} = F(v_i) + 1 − s(i)의 실제 궤도를 대각선 높이(v_i − i)로 그린 그림(Python 계산). 붉은 영역(v_i − i < 0)이 체크포인트를 잃은 구간이다.", "그림 0.4.")


# ---------------------------------------------------------------------------
# HTML Document Body (matching expanded Part 0 -> 1 -> 2 -> 3 A096303_guide.md)
# Uses a raw string + placeholder substitution to avoid brace/backslash escapes.
# ---------------------------------------------------------------------------
BODY_TEMPLATE = r"""
<header class="cover">
  <div class="kicker">OEIS A096303 &nbsp;/&nbsp; PROOF COMPANION &amp; READING GUIDE (완결 상세판)</div>
  <h1>이진 디지털 강 추측<br/>증명 동반 해설서</h1>
  <p class="subtitle">정의 모음(<code>F<sup>i</sup>(x)</code> 포함) → 정리·결론 선제시 → 상세 증명과 사고 과정 → 진화사·Lean 4 대응</p>
  <div class="meta">
    <span>기준 문서: <code>A096303_research.tex</code> (2026-12-20)</span>
    <span>형식화: <code>lean/</code> (Lean 4.19.0 core-only, <code>sorry</code>·<code>native_decide</code> 없음)</span>
  </div>
</header>

<div class="toc-grid">
  <div><b>0부</b> 모든 정의 · <code>F<sup>i</sup>(x)</code> · 기초 항등식</div>
  <div><b>1부</b> 정리 목록(무증명) → 정리 1 도출</div>
  <div><b>§1</b> 5단계 합류 (바닥 엔진)</div>
  <div><b>§3</b> 감소 클럭과 장벽 원리</div>
  <div><b>§4</b> 계수 올리기 · 큰 바닥</div>
  <div><b>§5</b> 증가 클럭과 늦은 출발</div>
  <div><b>§6</b> 자리올림 기하학 · 여유</div>
  <div><b>§7</b> 대각선 복귀 · 예외 (6,1,0)</div>
  <div><b>§8</b> 4-블록 불변량 (7B/8)</div>
  <div><b>§§9–12</b> 부호 재귀 · 기저 · 정확 강하</div>
  <div><b>§14</b> 정량적 한계 (명제 8)</div>
  <div><b>§§15–16</b> 진화사 · Lean 표 · 타 진법</div>
</div>

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 0</span>모든 정의와 표기 모음</div>

<p>이 해설서의 모든 변수는 특별히 명시하지 않는 한 정수이며, 구간 $[a, b]$는 정수 구간 $\{x \in \mathbb{Z} : a \le x \le b\}$이다. $[a, b)$, $(a, b]$도 마찬가지로 정수 구간이다.</p>

<h2>0.1 문제의 본질: 디지털 강과 합류</h2>
<ul>
  <li><b>자연수 집합:</b> $\mathbb{N} = \{0, 1, 2, \dots\}$.</li>
  <li><b>이진 로그와 비트 길이:</b> $\log m := \log_2 m$, 그리고 $m \ge 1$에 대하여
    $\operatorname{bits}(m) := 1 + \lfloor \log_2 m \rfloor$
    (예: $\operatorname{bits}(1)=1$, $\operatorname{bits}(7)=3$, $\operatorname{bits}(8)=4$).</li>
  <li><b>이진 자릿수 합 $s : \mathbb{N} \to \mathbb{N}$:</b>
    $s(0) = 0$, $s(2n) = s(n)$, $s(2n+1) = s(n) + 1$ ($n \ge 0$).
    즉 $s(x)$는 $x$의 이진 전개에서 $1$의 개수다 (예: $s(5)=s(101_2)=2$, $s(7)=s(111_2)=3$).</li>
  <li><b>한 스텝 사상 $F$와 상수 drift 사상 $T_c$:</b>
    $$F(x) := x + s(x), \qquad T_c(x) := F(x) + c = x + s(x) + c \quad (c \in \mathbb{N}).$$
    특히 $T_0 = F$다.</li>
  <li><b>반복 합성 $F^i(x)$ 및 $T_c^i(x)$:</b> 음이 아닌 정수 $i \in \mathbb{N}$에 대해 재귀적으로 정의한다.
    $$F^0(x) := x, \quad F^{i+1}(x) := F(F^i(x)); \qquad T_c^0(x) := x, \quad T_c^{i+1}(x) := T_c(T_c^i(x)).$$
    (예: $F^0(1)=1$, $F^1(1)=2$, $F^2(1)=3$, $F^3(1)=5$, $F^4(1)=7$, $F^5(1)=10$, …)</li>
  <li><b>강(river)과 합류(meeting):</b> $x$의 강(궤도)은 수열 $(F^i(x))_{i \ge 0}$다. 두 강 $x, y$가 <b>만난다(합류한다)</b>는 것은 어떤 $i, j \in \mathbb{N}$에 대해 $F^i(x) = F^j(y)$임을 뜻한다(두 시계 $i, j$가 같을 필요는 없다). 한 번 만나면 그 이후의 꼬리($F^{i+t}(x) = F^{j+t}(y)$, 모든 $t \ge 0$)는 완전히 같아진다.</li>
</ul>

<div class="thm">
  <span class="thm-head">정리 1 (이진 디지털 강 추측, OEIS A096303).</span>
  모든 정수 $x \ge 1$에 대하여 $F^i(x) = F^j(1)$을 만족하는 음이 아닌 정수 $i, j$가 존재한다.
</div>

<div class="box insight">
  <div class="box-title">동치 표현: 쌍별 합류 ↔ 공통점 존재</div>
  모든 $x \ge 1$의 강이 $1$의 강과 만나면, 임의의 두 강 $x, y$는 각각 $F^{j_1}(1)$, $F^{j_2}(1)$을 지나므로 $j = \max(j_1, j_2)$에서 $F^j(1)$을 공유한다. 반대로 <b>임의로 큰 $N$</b>에 대해 $[1, N]$에서 출발한 모든 강이 공유하는 한 점 $p$가 존재하면, 임의의 $x \ge 1$에 대해 $N \ge x$를 택해 $x$와 $1$이 모두 $p$를 지나므로 정리 1이 즉시 성립한다.
</div>

<h2>0.2 이 증명에서 쓰는 동역학 용어 (처음 읽는 분들을 위한 설명)</h2>
<p>원본 문제 $F(x) = x + s(x)$만 보면 단순하지만, 증명은 이 규칙을 다른 좌표로 옮겨 매 단계 빼는 값이 시간에 따라 달라지는 점화식을 다룬다. 앞으로 계속 등장할 용어들을 아주 작은 예시 규칙으로 먼저 고정하자.</p>
<div class="box insight">
  <div class="box-title">예시 규칙: 정수 $x$를 <code>10</code>에서 시작해, $i = 0, 1, 2, 3, 4, 5$마다 &nbsp;$x_{\text{다음}} = \max\{10,\; G(x) - s(i)\}$</div>
  <ul style="margin:3px 0 0 0;">
    <li><b>상태(state):</b> 지금 다루는 정수 값 $x$. &nbsp;<b>한 스텝 / 업데이트:</b> 규칙을 한 번 적용해 $x_{\text{다음}}$을 구하는 한 걸음(또는 그 식).</li>
    <li><b>클럭(clock):</b> 업데이트 식에 들어가는 시간 번호 $i$(또는 $t$). 증가($0,1,2,\dots$)하기도 하고 감소($2^n-1,\dots,0$)하기도 한다.</li>
    <li><b>궤도(orbit):</b> 시작값에서 규칙을 계속 적용하며 지나가는 값들의 수열.</li>
    <li><b>비용(cost):</b> 식에서 <b>빼 주는 항 $s(i)$</b>. 값이 클수록 상태가 많이 깎인다.</li>
    <li><b>바닥(floor)과 리셋(reset):</b> 매 스텝 뒤에 $\max\{H, \cdot\}$로 걸어 주는 최솟값 하한 $H$. 계산 결과가 $H$보다 작아지면 다시 $H$로 붙잡아 둔다(리셋).</li>
    <li><b>상한 비교(comparison):</b> 실제 궤도 $v_i$를 직접 쫓는 대신, 항상 같거나 더 크게 움직이는 단조로운 가짜 궤도 $X_i$를 옆에 두고 $v_i \le X_i$로 가두는 기법.</li>
  </ul>
</div>

<table class="book">
  <tr><th>클럭 $i$</th><th>현재 $x$</th><th>$G(x)$</th><th>비용 $s(i)$</th><th>$G(x)-s(i)$</th><th>바닥 10 적용 후 다음 $x$</th></tr>
  <tr><td>0</td><td>10</td><td>12</td><td>0</td><td>12</td><td>12</td></tr>
  <tr><td>1</td><td>12</td><td>14</td><td>1</td><td>13</td><td>13</td></tr>
  <tr><td>2</td><td>13</td><td>16</td><td>1</td><td>15</td><td>15</td></tr>
  <tr><td>3</td><td>15</td><td>19</td><td>2</td><td>17</td><td>17</td></tr>
  <tr><td>4</td><td>17</td><td>19</td><td>1</td><td>18</td><td>18</td></tr>
  <tr><td>5</td><td>18</td><td>20</td><td>2</td><td>18</td><td>18</td></tr>
</table>

<h2>0.3 단조 포락선 $G(x)$와 기초 항등식</h2>
<p><b>왜 필요한가:</b> 상한 비교에는 "$x \le y$이면 다음 값도 더 작거나 같다"는 단조성이 필요한데, $F(x)=x+s(x)$는 $2$의 거듭제곱마다 $s$가 뚝 떨어져 단조롭지 않다. 그래서 $G(x) := \max_{0 \le y \le x} F(y)$처럼 "지금까지의 최댓값"으로 계단식 덮개를 씌운다.</p>
<table class="book">
  <tr><th>$x$</th><th>0</th><th>1</th><th>2</th><th>3</th><th>4</th><th>5</th><th>6</th><th>7</th><th style="color:#9F1239;">8</th><th>9</th><th>10</th></tr>
  <tr><td>$s(x)$</td><td>0</td><td>1</td><td>1</td><td>2</td><td>1</td><td>2</td><td>2</td><td>3</td><td style="color:#9F1239;"><b>1</b></td><td>2</td><td>2</td></tr>
  <tr><td>$F(x)$</td><td>0</td><td>2</td><td>3</td><td>5</td><td>5</td><td>7</td><td>8</td><td><b>10</b></td><td style="color:#9F1239;"><b>9</b></td><td>11</td><td>12</td></tr>
  <tr><td>$G(x)$</td><td>0</td><td>2</td><td>3</td><td>5</td><td>5</td><td>7</td><td>8</td><td>10</td><td style="color:#00685F;"><b>10</b></td><td>11</td><td>12</td></tr>
</table>

<ol>
  <li><b>접두사 분해 ($0 \le z &lt; 2^a$):</b> $s(q2^a + z) = s(q) + s(z)$. 특히 $F(2^a + z) = 2^a + 1 + F(z)$.</li>
  <li><b>보수 항등식 ($0 \le z &lt; 2^a$):</b> $s(2^a - 1 - z) = a - s(z)$, 따라서 $F(2^a - 1 - z) = 2^a + a - 1 - F(z)$. 특히 <b>$G(2^a - 1) = F(2^a - 1) = 2^a + a - 1$</b> (예: $a=3 \implies G(7) = 10$).</li>
  <li><b>항등식 (1) — 자리올림 상한 (모든 $z \ge 0$):</b>
    $$G(2^a + z) \le 2^a + \max\{a - 1,\; 1 + G(z)\}. \tag{1}$$
    <i>예:</i> $a=3, z=9$일 때 $G(17) = 19 \le 8 + \max\{2, 1+11\} = 20$; $z=2$일 때 $G(10) = 12 \le 8 + \max\{2, 1+3\} = 12$ (등호!).</li>
  <li><b>피벗 항등식 (등호):</b> $2^a \mid P$ ($P &gt; 0$), $0 \le z &lt; 2^a$이면 $G(P + z) = \max\{G(P - 1),\; P + s(P) + G(z)\}$.<br/>
    <i>예:</i> $P=12, a=2, z=3$이면 $G(15) = 19 = \max\{G(11)=14,\; 12+2+G(3)=19\}$.</li>
  <li><b>단조 비교와 리셋 원리:</b> $\Phi_i(x) = \max\{H, G(x) + c_i\}$는 $x, H, c_i$에 대해 단조 비감소다. 바닥 $H$에서 시작한 비교 수열 $(X_i)$에 대해 $U_{i_0} \le H$, $U_{i+1} \le \Phi_i(U_i)$이면 항상 $U_i \le X_i$이며, $U_i \le H$일 때마다 손해 없이 $H$로 리셋해도 상한이 유지된다.</li>
</ol>

__SVG_F_VS_G__

<h2>0.4 대각선 재귀 <code>(diag)</code> — 왜 생각했고, 실제로 어떻게 움직이는가</h2>
<p><b>탄생 배경:</b> 원본 $T_c(x) = x + s(x) + c$를 블록 크기 $A = 2^h$, $c = A - h - 1$짜리 격자 위치 $x = qA + y$로 쓰자. $0 \le y &lt; A$이면 $y' = F(y) + s(q) - h - 1$인데, 행 끝점 $A-1$로부터 거꾸로 잰 좌표 $v := A - 1 - y$와 보수 항등식 $s(A-1-v)=h-s(v)$를 넣으면:</p>
<div class="disp">$$v' = A - 1 - y' = F(v) + 1 - s(q)!$$</div>
<p>음수 가지($-A \le y &lt; 0$)도 여좌표 $v := -1 - y$, 클럭 $i := q - 1$을 잡으면 <b>정확히 같은 식</b>이 튀어나온다. 즉 <code>(diag)</code>는 임의로 만든 식이 아니라 <b>원본 $T_c$를 행 끝에서 거꾸로 본 모습 그 자체</b>다.</p>
<div class="disp">$$v_{i+1} = F(v_i) + 1 - s(i) = v_i + s(v_i) + 1 - s(i) \qquad (v_i \ge 0). \tag{diag}$$</div>
<ul>
  <li><b>왜 "대각선"인가?</b> $v_i = i$를 대입하면 $+s(i)$와 $-s(i)$가 정확히 상쇄되어 $v_{i+1} = i + 1$, 즉 직선 $v_i = i$가 정확한 해가 된다!</li>
  <li><b>체크포인트(checkpoint):</b> $v_i \ge i$인 시각 $i$ ($v_i &gt; i$는 엄밀 체크포인트). &nbsp;<b>거리 좌표:</b> 경계 $C = P\cdot 2^k$가 정해졌을 때 $r_i := C - v_i$.</li>
</ul>

__SVG_DIAG_ORBITS__

<table class="book">
  <tr><th>클럭 $i$ (궤도 $v_1=2$)</th><th>1</th><th>2</th><th>3</th><th>4</th><th>5</th><th>6</th><th>7</th><th style="color:#9F1239;">8</th><th>9</th><th>10</th><th>11</th></tr>
  <tr><td>상태 $v_i$</td><td>2</td><td>3</td><td>5</td><td>6</td><td>8</td><td>8</td><td>8</td><td style="color:#9F1239;"><b>7</b></td><td>10</td><td>11</td><td>13</td></tr>
  <tr><td>대각선 차이 $v_i - i$</td><td>+1</td><td>+1</td><td>+2</td><td>+2</td><td>+3</td><td>+2</td><td>+1</td><td style="color:#9F1239;"><b>−1</b></td><td>+1</td><td>+1</td><td>+2</td></tr>
  <tr><td>$s(v_i) - s(i)$</td><td>0</td><td>+1</td><td>0</td><td>+1</td><td>−1</td><td>−1</td><td>−2</td><td style="color:#00685F;"><b>+2</b></td><td>0</td><td>+1</td><td>0</td></tr>
</table>
<p class="note-sm"><b>읽는 법:</b> $v_1=2$는 <code>8=1000₂</code>를 먼저 밟은 직후 $i=7$의 큰 비용($s(7)=3$)을 맞아 $v_8=7 &lt; 8$로 잠시 대각선 아래로 빠졌지만, 바로 다음 스텝($s(7)-s(8)=+2$)에 $v_9=10$으로 회복한다. 반면 $(57,69)$처럼 여유가 $+12$뿐이면 <code>63=111111₂</code> 앞의 높은 비용들에 눌려 $v_{64}=60$까지 추락한다(§7에서 여유 16을 요구하는 이유!).</p>

<h2>0.5 두 비교 프로세스: 감소 클럭 $\mathcal{R}_b(H)$ vs 증가 클럭 $Z_H(i)$</h2>
<ul>
  <li><b>감소 클럭 비교와 $\mathcal{R}_b(H)$ (§§3–4, 6, 9):</b> 부호 재귀는 시각이 $t = U, \dots, 1$로 내려가고, 클럭 열 $[0, 2^{n+1})$의 앞 절반은 최상위 비트 덕분에 비용이 $+1$ 커서 깊이 $n$ 귀납법이 깔끔하다. <b>정의:</b> $H \ge 2$, $b \in \mathbb{Z}$, 깊이 $n \in \mathbb{N}$(총 $2^n$스텝)에서 $x = H$로 시작해 클럭을 <b>$i = 2^n - 1, \dots, 0$으로 내리며</b>
    $x \gets \max\{H,\; G(x) + b - s(i)\}$를 반복할 때, 모든 깊이 $n$과 시각의 최댓값 상한이 $\mathcal{R}_b(H)$다.</li>
</ul>
<table class="book">
  <tr><th>$\mathcal{R}_0(17)$ 깊이 3 ($i$ 이진수)</th><th>7 (<code>111</code>)</th><th>6 (<code>110</code>)</th><th>5 (<code>101</code>)</th><th>4 (<code>100</code>)</th><th>3 (<code>011</code>)</th><th>2 (<code>010</code>)</th><th>1 (<code>001</code>)</th><th>0 (<code>000</code>)</th></tr>
  <tr><td>비용 $s(i)$</td><td>3</td><td>2</td><td>2</td><td>1</td><td>2</td><td>1</td><td>1</td><td>0</td></tr>
  <tr><td>스텝 뒤 상태 $x$</td><td>17 <i>(리셋)</i></td><td>17</td><td>17</td><td>18</td><td>18</td><td>19</td><td>21</td><td><b>24</b></td></tr>
</table>
<ul>
  <li><b>증가 클럭 비교 $Z_H(i)$ (§§5, 10, 12):</b> <code>(diag)</code>에서 $i = 2^j + t$ ($t=0,1,\dots,2^j-1$)로 쓰면 클럭 $t$가 <b>올라가며</b> $v' = F(v) - s(t)$로 움직인다. <b>정의:</b> $Z_H(0) := H$, $Z_H(i+1) := \max\{H,\; G(Z_H(i)) - s(i)\}$.<br/>
    <i>예 ($H=36$, 처음 9스텝):</i> <code>36 →(s=0) 38 →(1) 40 →(1) 42 →(2) 43 →(1) 46 →(2) 48 →(2) 50 →(3) 50 →(1) 52</code>.</li>
</ul>

<h2>0.6 나머지 핵심 대상 — 직관과 작은 예시</h2>
<ul>
  <li><b>허용 접두사 (§8):</b> 홀수 $n \ge 1$의 이진 전개에 연속된 <code>00</code>이 없을 때. <code>00</code>이 있으면 빌림 시 자릿수 합이 <b>늘어난다</b> — 불허 예: $9 = 1001_2$($s=2$)에서 $9-2=7=111_2$($s=3$, <b>+1</b>); 허용 예: $11 = 1011_2$($s=3$)에서 $11-d$ ($d=1..4$)의 자릿수 합은 $2,2,1,3$ (증가 없음).</li>
  <li><b>파라미터 타워 $(K_r)_{r \ge 0}$ (§§9–13):</b> $K_0 := 11$, $K_{r+1} := 2^{K_r + 1}$ ($K_1 = 4096$, $K_2 = 2^{4097} \approx 10^{1233}$, …). §12에서 크기 $K_{r+1}$짜리 부호 재귀 안에 <b>로그 크기($\approx K_r$)</b>의 자기 복사본을 끼워 넣기 때문에 지수탑 모양이 된다. <span style="color:#486478;font-size:7.7pt;">(참고: <code>lean/</code>의 <code>DRSigned.lean</code>은 <code>4096</code>이 인덱스 <code>0</code>이라 <code>lean</code>의 $K_q$가 해설서의 $K_{q+1}$.)</span></li>
  <li><b>부호 재귀 <code>(rule)</code> 및 $P_e(K)$ (§§9–13):</b> 짝수 $K \ge 2$, $U := 2^{K/2}$, $e \in \{0, 1\}$. 클럭을 $t = U, U-1, \dots, 1$로 내리며
    $$y' = \begin{cases} F(y) - s(t - 1) &amp; (y \ge 0), \\ y + K - s(-1 - y) - s(t - 1 + e) &amp; (y &lt; 0). \end{cases} \tag{rule}$$
    기준선 $y=0$ 아래로 빠질 때 행을 하나 빌려 오면서 보수 항등식으로 $+K - s(-1-y)$가 붙는다. $e$는 §13 구간 3($e=1$)과 §12 내부 복사본($e=0$)을 통합하는 스위치. <b>$P_e(K)$</b>는 초기 구간 $[-(8K)^{10}, 20K]$ 전체가 $t=1$ 직후 <b>단 하나의 최종값</b>을 낸다는 합류 성질이다.<br/>
    <i>장난감 예시 ($K=4, U=4, e=0$):</i> $y_0 = -2 \to -1 \to 2 \to 2 \to \mathbf{3}$, &nbsp;$y_0 = 0 \to -2 \to 0 \to -1 \to \mathbf{3}$, &nbsp;$y_0 = 1 \to 0 \to -1 \to 2 \to \mathbf{3}$ (4스텝 만에 모두 <code>3</code>으로 합류!).</li>
  <li><b>국소 5단계 사상 $S, T$ (§1, §11):</b> $I = [-5, 5] \cap \mathbb{Z}$ 위에서 $S(x) := F(x)-5$ ($x \ge 0$), $5-F(-1-x)$ ($x &lt; 0$), $T(x) := S(x)+1$.<br/>
    <i>예:</i> $S(-4)=5-F(3)=0, T(-4)=1$; &nbsp;$S(-1)=5-F(0)=5, T(-1)=6$; &nbsp;$S(1)=F(1)-5=-3, T(1)=-2$.</li>
</ul>

<h2>0.7 기호 빠른 찾아보기 (요약 색인)</h2>
<table class="book">
  <tr><th style="width:28%;">기호</th><th>한 줄 뜻</th><th style="width:12%;">위치</th></tr>
  <tr><td>$s(x), F(x), T_c(x), F^i(x)$</td><td>이진 <code>1</code>의 개수, $x+s(x)$, $F(x)+c$, $i$회 반복 합성</td><td>§0.1</td></tr>
  <tr><td>$G(x)$</td><td>$\max_{0 \le y \le x} F(y)$ (단조 포락선)</td><td>§0.3</td></tr>
  <tr><td><code>(diag)</code>, $r_i$</td><td>$v_{i+1}=F(v_i)+1-s(i)$, 체크포인트 $v_i \ge i$, $r_i = C - v_i$</td><td>§0.4</td></tr>
  <tr><td>$\mathcal{R}_b(H)$, $Z_H(i)$</td><td>감소 클럭 최댓값 상한 / 증가 클럭 비교 수열</td><td>§0.5</td></tr>
  <tr><td>허용 접두사, $K_r$</td><td><code>00</code> 없는 홀수 / $K_0=11, K_{r+1}=2^{K_r+1}$</td><td>§0.6</td></tr>
  <tr><td><code>(rule)</code>, $P_e(K)$, $S, T$</td><td>부호 재귀 / 합류 성질 / $[-5,5]$ 5단계 사상</td><td>§0.6</td></tr>
</table>

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 1</span>뼈대 먼저 보기: 주 정리들이 정리 1을 어떻게 만드는가</div>

<p>기술적인 증명으로 들어가기 전에, <b>아래 정리들만 참이라고 가정하고</b> 전체 구조가 어떻게 정리 1을 즉시 낳는지 끝까지 확인한다.</p>

<h2>1.1 핵심 정리 목록 (증명은 2부에서)</h2>
<table class="book">
  <tr><th style="width:24%;">정리</th><th>진술 (증명 생략)</th></tr>
  <tr><td><b>보조정리 1</b> (§1)<br/>5단계 합류</td><td>$I = [-5, 5]$의 모든 $x$에 대해 $(T \circ T \circ S \circ T \circ S)(x) = 1$.</td></tr>
  <tr><td><b>보조정리 2</b> (§4)<br/>계수 한 칸 올리기</td><td>$b \le 2$, $H \le 2^\ell$, $\mathcal{R}_{b-1}(H) \le 2^\ell$이면 $n_0 = \lceil 3\ell/2 \rceil + 5$에 대해 $\mathcal{R}_b(H) \le H + (2n_0 + 2)2^{n_0} &lt; 2^{2n_0}$.</td></tr>
  <tr><td><b>보조정리 3</b> (§4)<br/>큰 바닥 감소 한계</td><td>$H &gt; 2^{63}$, $b \le 2$이면 $\mathcal{R}_b(H) \le 2^{H/4}$.<br/><i>따름정리 (§13):</i> $r \ge 4$, $k = K_{r-1}+1 = 2^u+1$ ($u &gt; 2^{63}$)이면 $\mathcal{R}_1(k) \le 1.8k$.</td></tr>
  <tr><td><b>보조정리 3'</b> (§5)<br/>증가 클럭 · 늦은 출발</td><td>(1) $Z_{36}(i) \le 68$, $j \ge 9$마다 $Z_{36}(2^j) = 36$. (2) $H = 2^p$ ($p \ge 6$)이면 $Z_H(i) \le H^3$. (3) <b>한 박자 빠른 복귀:</b> $j \ge 6p + 3$이면 $[2^j, 2^{j+1})$ 안에 $v_i \in [0, H]$로 들어간 궤도는 음수 전까지 $v \le H^3$을 유지하고, 비교 수열은 끝점 한 스텝 전($2^{j+1}-1$)에 이미 $H$로 복귀한다.</td></tr>
  <tr><td><b>보조정리 4</b> (§6)<br/>자리올림 여유</td><td>$k \ge 9$에서 $R = 0$으로 시작해 $j = k+15, \dots, 0$으로 $R \gets \max\{k-2, G(\max(0, R-1))\} - s(j)$를 돌리면 최댓값 $M$과 최종값 $R_*$가 $M &lt; 4k$, $R_* + 2\operatorname{bits}(M) + 4 \le 2k$.</td></tr>
  <tr><td><b>보조정리 5</b> (§7)<br/>대각선 복귀</td><td>$B = 2^m$ ($m \ge 12$)에서 $0 \le a \le v_a &lt; B$이고 $a \le 56$ 또는 $v_a \ge a + 16$이면, <code>(diag)</code>가 $[0, B)$에서 처음 벗어나는 곳은 반드시 위쪽($v_i \ge B$, 시각 $i \le B$).</td></tr>
  <tr><td><b>보조정리 6</b> (§8)<br/>끝점 한계</td><td>$B = 2^m$ ($m \ge 12$)에서 $B/2 \le i \le B$ 동안 <code>(diag)</code>가 유지되고 $0 \le v_i &lt; B$이면 $v_B \le 7B/8$. (특히 $B=4096 \implies v_{4096} \le 2061$.)</td></tr>
  <tr><td><b>명제 7</b> (§§9–12)<br/>부호 재귀 강하</td><td>모든 $r \ge 1$에 대해 $P_0(K_r)$와 $P_1(K_r)$가 모두 성립한다.</td></tr>
</table>

__SVG_ARCH__

<h2>1.2 상기 정리들이 성립하면 정리 1이 즉시 성립한다 (§13 완결 도출)</h2>
<p>임의의 $r \ge 4$를 고르고 거대한 매개변수 다섯 개를 잡는다.</p>
<div class="disp">$$h := K_r = 2^k \quad (k = K_{r-1} + 1), \qquad A := 2^h, \qquad c := A - h - 1, \qquad a := 2^{c-1} - 1, \qquad N := (4a + 1)A^2.$$</div>
<p class="note-sm"><i>왜 $r \ge 4$인가?</i> $k = 2^u + 1$에서 $u = K_{r-2} + 1 \ge K_2 + 1 = 2^{4097} + 1 &gt; 2^{63}$이 되어 <b>보조정리 3 따름</b> $\mathcal{R}_1(k) \le 1.8k$가 즉시 성립하기 때문이다.</p>

__SVG_THREE_INTERVALS__

<ol>
  <li><b>출발점 진입:</b> $N &lt; 2^{c+1+2h}$이므로 $x \in [1, N]$이면 $s(x) \le c + 1 + 2h \le 2c$. $F(x)$는 엄밀히 증가하고 한 번에 최대 $2c$만큼 뛰므로, $[1, N]$의 모든 궤도는 언젠가 $N + [0, 2c]$에 들어온다.</li>
  <li><b>세 구간의 앞자리 $(c, c, c+1)$:</b> 길이 $A^2 = 2^{2h}$짜리 세 연속 구간 $[N, N+A^2)$, $[N+A^2, N+2A^2)$, $[N+2A^2, N+3A^2)$의 앞자리는 <code>4a+1</code>, <code>4a+2</code>, <code>4a+3</code>이다. $s(a) = c - 1$이므로 끝 두 비트(<code>01</code>, <code>10</code>, <code>11</code>)에 따라 자릿수 합이 정확히 <b>$c, c, c+1$</b>이다. 따라서 상대 거리 $w \in [0, A^2)$의 업데이트 $F$는 구간 1·2에서 $T_c(w)$, 구간 3에서 $T_{c+1}(w)$가 된다(경계 스텝은 입력값이 속한 구간의 규칙 사용).</li>
  <li><b>구간 1 &amp; 2의 공통 동역학과 두 균일 상한:</b> 상대 거리를 $qA + y$로 쓰면 $T_c$는 ($c = A - h - 1$ 대입):
    <ul>
      <li>$0 \le y &lt; A$ (양수 가지): $y' = F(y) + s(q) - h - 1$. 여좌표 $v = A - 1 - y$, 클럭 $i = q$에서 정확히 <code>(diag)</code>: $v' = F(v) + 1 - s(i)$.</li>
      <li>$-A \le y &lt; 0$ (음수 가지): $y' = y + s(q-1) - 1 - s(-1-y)$. 여좌표 $v = -1 - y$, 클럭 $i = q - 1$에서 역시 정확히 <code>(diag)</code>.</li>
      <li><b>재표기(relabelling):</b> 음수 가지에서 $v' \ge A$이면 $0 \le v' - A \le h$이고 $(q+1)A - 1 - v' = qA - 1 - (v' - A)$로 고쳐 써서, 물리적으로 1스텝 진행하되 행 번호를 $q$에 머물고 클럭을 $q-1$로 감는다.</li>
    </ul>
    이제 $J := 2^{6k+3}$에 대해: <i>(양수 상한)</i> 전환 시 $-h-1 \le y' &lt; 0$ 또는 $y' \le h$, 이후 $y' = F(y) - 1 - s(A-1-q)$이므로 <b>보조정리 3 따름</b>으로 항상 $y \le h + 1.8k$. <i>(음수 상한 · 재표기 유일성)</i> 음수 진입은 $v \le h$, <b>보조정리 3'(3)</b> 덕분에 $i \ge J$에서 진입하면 $v \le h^3 &lt; A$, 끝($i=A-1$)까지 가면 $v_{A-1} \le h$. 또 재표기($v' \ge A$)는 증가량 $\le h+1$ 때문에 $q \ge (A-h)/(h+1) &gt; J + 1$에서만 발생하므로 <b>구간당 최대 1회, 언제나 늦은 시각 $q-1 \ge J$</b>에 일어난다.</li>
  <li><b>구간 1 → 구간 2 → 좁은 띠 $[-h-1, h+1.8k]$:</b>
    <ul>
      <li><i>구간 1:</i> 진입값 $[0, 2c]$는 행 0($y \le 2c$) 또는 행 1($v \ge 2h+1$). <b>보조정리 5</b>로 행 $A$ 이전에 음수 가지 진입 후 행 $A$ 도달. $y_A \ge 0$이면 구간 2 행 0 작은 출발($y \le h+1.8k$). $y_A &lt; 0$이면 구간 1의 음수 가지를 한 번 더 돌려: $v_A \ge A$($v_A=A$, 재표기 후 구간 2 행 1 작은 출발 $y=h-2$), $v_A &lt; 0$(행 1 작은 출발 $0 \le y \le h$), 또는 $0 \le v_A &lt; A$(마지막 진입 $i \ge J$면 $v_A \le h^3$, 아니면 <b>보조정리 6</b>으로 $v_A \le 7A/8$ → 구간 2 행 0 큰 출발 $y \in [A/8 - 1, A)$).</li>
      <li><i>구간 2:</i> 행 0 큰 출발은 <b>보조정리 5</b>로 늦은 시각($i \ge J$)에 음수 진입 후 띠 도착. 작은 출발(행 0의 $[0, h+1.8k]$ 또는 행 1의 $[0, h]$)은 행 3 안에 음수 진입하며, 유일한 예외적 진입 $(1, 0)$조차 행 5에서 $v_5 = h - s(5) \ge 5$가 되어 <b>보조정리 5</b>가 행 $A$ 이전에 재표기를 강제하고 늦은 클럭($\ge J$)으로 띠에 도착한다.</li>
    </ul>
    <b>결론:</b> $[1, N]$의 모든 궤도는 띠 $N + 2A^2 + y_0$ ($-h-1 \le y_0 \le h + 1.8k$)의 한 점을 방문한다.</li>
  <li><b>구간 3 ($T_{c+1}$)과 명제 7 ($P_1(h)$)로 단일 공통점 완성:</b> 띠 위의 점을 $N + 2A^2 + jA + y_j$로 쓴다.
    $j = 0 \to 1$에서 $y_0 \ge 0$이면 $y_1 = F(y_0) - h \in [-h, h]$, $y_0 &lt; 0$이면 입력이 구간 2라 $y_1 = y_0 + h - 1 - s(-1-y_0) \in [-k-2, h-2]$. 어느 쪽이든 $-2h \le y_1 \le h$.
    $1 \le j &lt; A$에서 $t := A - j$라 두면 $s(j) = h - s(t-1)$, $s(j-1) = h - s(t)$이므로 구간 3의 $T_{c+1}$은
    $$y_{j+1} = \begin{cases} F(y_j) - s(t-1) &amp; (y_j \ge 0), \\ y_j + h - s(-1-y_j) - s(t) &amp; (y_j &lt; 0), \end{cases}$$
    즉 <b>부호 재귀 <code>(rule)</code>의 $K = h, e = 1$</b>과 글자 하나까지 똑같다!
    양수 초과분은 <b>보조정리 3 따름</b>으로 $y_j \le h + 1.8k &lt; A$, 음수 $w = -1 - y_j$는 초기·재진입값이 $\le 2h = 2^{k+1}$이라 <b>보조정리 3'(2)</b>로 $w \le (2h)^3 &lt; A$. 시각 $t = 2^{h/2}$에서 모든 궤도가 $[-(2h)^3-1, h+1.8k] \subseteq [-(8h)^{10}, 20h]$ 안에 있으므로 <b>명제 7의 $P_1(h)$</b>에 의해 $t = 1$ 직후 <b>단일 공통점 $p^*$</b>를 지난다! $r \ge 4$를 키우면 $N \to \infty$이므로 정리 1이 완성된다. $\square$</li>
</ol>

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 2</span>각 정리의 상세 증명과 사고 과정</div>

<h2>§1. 보조정리 1 — 5단계 합류 (바닥 엔진)</h2>
<div class="thm">
  <span class="thm-head">보조정리 1.</span>
  $I = [-5, 5]$ 위에서 $S(x)=F(x)-5$ ($x \ge 0$), $5-F(-1-x)$ ($x &lt; 0$), $T(x)=S(x)+1$일 때 $(T \circ T \circ S \circ T \circ S)(x) = 1$.
</div>
<p>$0 \le r \le 5$를 $r = 2b + d$ ($b \in \{0,1,2\}, d \in \{0,1\}$)로 쓰면 $F(r) = 2b + [b &gt; 0] + 2d$이다. 여섯 값을 전부 적어 보면 치역에 뚜렷한 <b>구멍</b>이 있다.</p>
<table class="book">
  <tr><th>$r$</th><th>0</th><th>1</th><th>2</th><th>3</th><th>4</th><th>5</th><th>빠진 값 (구멍)</th></tr>
  <tr><td>$s(r)$</td><td>0</td><td>1</td><td>1</td><td>2</td><td>1</td><td>2</td><td rowspan="2" class="accent-cell"><b>1, 4, 6</b> 부재<br/>유일 원상: $0\to 0$, $1\to 2$ ($3,4\to 5$)</td></tr>
  <tr><td>$F(r)$</td><td>0</td><td>2</td><td>3</td><td>5</td><td>5</td><td>7</td></tr>
</table>
<p>$S$의 정의에 대입하면 $S([0,5]) = \{-5,-3,-2,0,2\}$, $S([-5,-1]) = \{0,2,3,5\}$이므로 다음 세 사실이 떨어진다.</p>
<ol>
  <li>$S(I) = \{-5,-3,-2,0,2,3,5\} \subseteq I \setminus \{-4,-1,1,4\}$.</li>
  <li>$S(x) = -3 \iff F(x) = 2 \iff x = 1$ (유일 원상).</li>
  <li>$S(x) = 5 \iff F(-1-x) = 0 \iff x = -1$ (유일 원상).</li>
</ol>
<p>$D := T \circ S$, $A := \{-4, 3, 4\}$로 두자. $S(I)$에 $-1, 1$이 없으므로 $S^2(I)$에는 $-3, 5$도 없다. 즉 $D(I) = S^2(I) + 1 = \{-4, -1, 1, 3, 4\} = A \cup \{-1, 1\}$. 이제 $A$에서는 $S(-4)=S(3)=S(4)=0 \implies S^2(A)=\{-5\} \implies D(A)=\{-4\} \subseteq A$이고, $\{-1,1\}$에서는 $S(-1)=5 \to S(5)=2$, $S(1)=-3 \to S(-3)=2$라 $D(\{-1,1\})=\{3\} \subseteq A$다. 따라서 $D^2(I) \subseteq \{-4, 3\} \subseteq A$, 마지막으로 $T(A) = S(A)+1 = \{1\}$. $\square$</p>

__SVG_FIVE_STEP__

<h2>§3. 감소 클럭과 장벽 원리 (유한 표가 사라진 이유)</h2>
<div class="box naive">
  <div class="box-title">소박한 시도 → 어디서 깨지나: "감소 클럭을 깊이 $n$마다 함수표로 검증하자"</div>
  round 1은 실제로 함수표 5개를 <code>native_decide</code>로 확인했다. 하지만 $b = 0$일 때는 <b>무한히 많은 앞 블록($q &gt; 0$)이 한 칸의 장벽 $B$를 절대 못 넘는다</b>는 사실만으로 모든 깊이 $n$이 단 한 줄에 끝난다!
</div>

<div class="thm">
  <span class="thm-head">장벽 원리 (완전 증명).</span>
  $b = 0$, $B \ge H + 1$, $a \ge 1$, $G(B) \le B + a$, $G(B-1) \le B + 1$이라 하자. 클럭을 $i = q2^a + j$ ($0 \le j &lt; 2^a$)로 나누면, $q &gt; 0$인 블록이 $x \le B$로 진입할 때 반드시 $B$ 이하로 나온다.
</div>
<ul>
  <li><b>첫 스텝 ($j = 2^a - 1$):</b> $s(i) = s(q) + a \ge a + 1 \implies G(x) - s(i) \le G(B) - (a+1) \le B - 1$. ($H \le B-1$.)</li>
  <li><b>내부 ($1 \le j \le 2^a - 2$):</b> $s(q) \ge 1, s(j) \ge 1 \implies s(i) \ge 2 \implies G(x) - s(i) \le G(B-1) - 2 \le B - 1$.</li>
  <li><b>마지막 ($j = 0$):</b> $s(i) = s(q) \ge 1 \implies G(x) - s(i) \le G(B-1) - 1 \le B$.</li>
</ul>
<p>출발값 $H &lt; B$이므로 <b>마지막 블록 $q = 0$ 직전에도 반드시 $x \le B$</b>다. 세 가지 적용은 전부 손계산된다.</p>
<table class="book">
  <tr><th>바닥 / 변형</th><th>장벽 $(B, a)$</th><th>마지막 블록 $q=0$ 손계산</th><th>결론</th></tr>
  <tr><td>$H = 17$</td><td>$B=18, a=2$<br/>($G(17)=19, G(18)=20$)</td><td>비용 <code>2,1,1,0</code>: $j=3 \to \max(17, 20-2)=18$, $j=2 \to \max(17, 20-1)=19$, $j=1 \to G(19)-1=21$, $j=0 \to G(21)=24$.</td><td><b>$\mathcal{R}_0(17) \le 24$</b></td></tr>
  <tr><td>$P = 2^d$ ($d=5,6,7$)<br/>$H = P + 4$</td><td>$B=P+5, a=3$<br/>($G(P+5) \le P+8$, $G(P+4) \le P+6$)</td><td>초과분 $z$: 앞 4스텝(비용 합 $8$)에서 증가 $\le 4$라 $5+16-8=13 \le 14$; 뒤 4스텝(비용 합 $4$)에서 증가 $\le 5$라 $13+20-4=29 \le 30$.</td><td><b>$\mathcal{R}_0(36)\le 61$<br/>$\mathcal{R}_0(68)\le 93$<br/>$\mathcal{R}_0(132)\le 157$</b></td></tr>
  <tr><td>§3.1 특수 변형<br/>$x'=\max(0,\max(10,G(x))-s(i))$</td><td>$B=9, a=2$<br/>($G(9)=11, G(8)=10$)</td><td>비용 <code>2,1,1,0</code>: $\max(10,11)-2=9 \to \max(10,11)-1=10 \to G(10)-1=11 \to G(11)=14$.</td><td><b>최댓값 $\le 14$</b><br/>(§9에서 사용)</td></tr>
</table>

__SVG_BARRIER_R0__

<h2>§4. 계수 올리기 (보조정리 2)와 큰 바닥 (보조정리 3)</h2>
<p>깊이 $n+1$의 클럭열을 반으로 쪼개면 <b>앞 절반은 계수 $b-1$짜리 깊이 $n$ 실행</b>(최상위 비트 $2^n$이 비용 $+1$), <b>뒤 절반은 계수 $b$짜리 깊이 $n$ 실행</b>이다.</p>
<ul>
  <li><b>워밍업 $\mathcal{R}_1(17) \le 2048$:</b> $n \ge 7$이면 앞 절반($\le 24$) 뒤 첫 세 비용이 $n, n-1, n-1 \ge 7, 6, 6$. $G(24)=27 \implies 21 \to 19 \to 17$로 세 스텝 만에 바닥에 꽂힌다! $n \le 7$은 $17 + 12\cdot 128 = 1553 &lt; 2048$.</li>
  <li><b>보조정리 2 증명:</b> $b \le 2, H \le 2^\ell, \mathcal{R}_{b-1}(H) \le 2^\ell$, $n_0 := \lceil 3\ell/2 \rceil + 5$.
    <ul>
      <li><i>$n \ge n_0$:</i> 뒤 절반을 바닥 출발과 앞 절반 끝점($\le 2^\ell$) 출발 두 개로 돌린다. $j = 0, \dots, a-1$ ($a \le 2^\ell$) 동안 위 궤도가 $(H, 2^\ell]$에 머문다고 하면 비용은 $n - s(j)$, 증가량은 $\le \ell + 2 - n + s(j)$. 각 비트 위치 $q &lt; \ell$은 주기 $2^{q+1}$의 전반부 $2^q$개가 <code>0</code>이므로 $1$이 최대 $a/2$번 나와 $\sum_{j &lt; a} s(j) \le \ell a / 2$. 누적 변화는 $\le (3\ell/2 + 2 - n)a \le -3a$이므로 $a \le 2^\ell$에서 $2^\ell$ 초과도 불가, $2^\ell$ 스텝 내내 바닥 미도달도 불가($2^\ell - 3\cdot 2^\ell &lt; 0 &lt; H$)!</li>
      <li><i>$n \le n_0$:</i> 길이 $\le 2^{n_0}$, $x &lt; 2^{2n_0}$ 동안 증가 $\le 2n_0 + 2$, $n_0 \ge 7$에서 $2n_0+3 &lt; 2^{n_0}$이므로 최초 위반 모순으로 $x \le H + (2n_0+2)2^{n_0} &lt; 2^{2n_0}$. $\square$</li>
    </ul>
  </li>
  <li><b>중간 바닥 <code>132</code> 연쇄:</b> $\mathcal{R}_0(132) \le 157 &lt; 2^8$에 보조정리 2의 지수 상한 $2n_0$을 두 번 쓰면 $\ell=8 \to n_0=17 \to \mathbf{\mathcal{R}_1(132) \le 2^{34}}$, $\ell=34 \to n_0=56 \to \mathbf{\mathcal{R}_2(132) \le 2^{112}}$. 피벗 $2^{63}$ 위 초과분을 누르면 $H \le 2^{63}$에서 <b>$\mathcal{R}_1(H) \le 2^{63} + 2^{112} &lt; 2^{113}$</b>.</li>
  <li><b>보조정리 3 ($H &gt; 2^{63}, b \le 2 \implies \mathcal{R}_b(H) \le 2^{H/4}$):</b> $p := \lceil \log H \rceil \ge 64$. $b = -p$에서 $\mathcal{R}_{-p}(H) = H \le 2^p$. 이후 매 단계 <b>더 정밀한</b> 지수 $\ell' = n_0 + \lceil \log(2n_0+3) \rceil$을 쓰면 $\ell \ge 64$에서 $2n_0+3 \le 4\ell$, $\ell' \le 1.5\ell + 8.5 + \log\ell \le \frac{7}{4}\ell$. $p+2$번 올리면 최종 지수 $\le p(7/4)^{p+2}$, 분모 $2^{p-1}$과의 비율이 $p=64$에서 $0.0762 &lt; 1/4$이고 $p \mapsto p+1$마다 $\frac{p+1}{p}\cdot \frac{7}{8} \le \frac{455}{512} &lt; 1$로 감소한다. $H &gt; 2^{p-1}$이므로 $p(7/4)^{p+2} \le H/4$. $\square$</li>
</ul>
<div class="box const">
  <div class="box-title">왜 하필 63과 132인가? (및 $\ell=8$ 보충)</div>
  보조정리 3의 비율이 $1/4$ 아래로 떨어지는 첫 깔끔한 지수가 $p = 64$($H &gt; 2^{63}$)다. $H \le 2^{63}$에서 피벗 $2^{63}$을 빼면 작은 바닥이 $64$ 근처에 모이고, 장벽 원리가 가장 깔끔한 $2^7 + 4 = 132$가 이를 덮는다. (참고: $\ell=8$에 정밀 지수 $\ell'$을 쓰면 $23 \to 47$로 더 좁아지지만, 논문은 한 줄로 쓰려고 단순한 $2n_0$, 즉 $34 \to 112$를 택했다.)
</div>

<h2>§5. 증가 클럭과 늦은 출발 (보조정리 3')</h2>
<p><code>(diag)</code>에 $i = 2^j + t$ ($0 \le t &lt; 2^j$)를 넣으면 $s(i) = 1 + s(t)$의 $+1$이 상쇄되어 $v' = F(v) - s(t)$가 된다. 이를 지배하는 것이 $Z_H(0)=H$, $Z_H(i+1) = \max\{H, G(Z_H(i)) - s(i)\}$다.</p>
<ol>
  <li><b>$Z_{36}(i) \le 68$, $Z_{36}(2^j) = 36$ ($j \ge 9$):</b>
    <ul>
      <li><i>첫 8-블록 ($i=0..7$):</i> $63$ 미만에서 증가 $\le 5$. 첫 7스텝(비용 합 $9$) $\le 36+35-9=62$, 8번째(비용 $3$) $\le 64 \le 66$.</li>
      <li><i>중간 장벽 ($P = 32, 64$):</i> $G(34)=36, G(36)=38$ 및 $G(66)=69, G(68)=70$이라 둘 다 $G(P+2)\le P+5, G(P+4)\le P+6$. 접두사 비용 $\ge 1$인 8-블록에 $P+2$ 이하로 진입하면 첫 스텝 $\le P+4$, 내부 6스텝 비용 $\ge 2 \implies \le P+4$, 마지막($t=7$) 비용 $\ge 4 \implies \le P+2$! $P=64$면 전 구간 $\le 68$.</li>
      <li><i>끝 16스텝 수축 ($i = 2^j - 16..2^j - 1$, $j \ge 9$):</i> 비용은 $j - 4 + s(t) \ge 5 + s(t)$. $66$ 출발 시 $t=0 \to 64$, $t=1,2 \to 63$, $t=3 \to 62$. 남은 12스텝은 모두 비용 $\ge 6$(증가 $\le 5$). $\sum_{t=0}^{15} s(t) = 32$라 전체 비용 합 $\ge 88$. 바닥 미도달 시 끝값 $\le 62 + 60 - 88 = 34 &lt; 36$ — 모순!</li>
    </ul>
  </li>
  <li><b>일반 바닥 $H = 2^p$ ($p \ge 6$) $\implies Z_H(i) \le H^3$:</b> $6 \le p \le 12$는 $P=2^{13}$, $13 \le p \le 15$는 $P=2^{16}$ 위에서 $Z_{36}$과 비교 ($P + 68 \le H^3$). $p \ge 16$은 강한 귀납법: $a = 3p-1, P = 2^a, J = a - \lceil \log(8p) \rceil, p' = \lceil \log(3p) \rceil, H' = 2^{p'}, L = 2^{3p'}$. ($6 \le p' &lt; p$, $J \ge 6p'+1$, $P + L \le 2P = H^3$.)</li>
  <li><b>한 박자 빠른 복귀:</b> $j \ge 6p+3$이면 마지막 $H^3+1$개 인덱스 $t \in [2^j - 2^{3p} - 1, 2^j - 1]$에서 $s(t) \ge j - 3p - 1 \ge 3p+2$라 $W \in (H, H^3]$가 매 스텝 $2$씩 줄어 <b>$2^{j+1}-1$에서 이미 $H$로 복귀</b>.</li>
  <li><b>작은 늦은 출발 ($264 \le i &lt; 512$):</b> $i = 8q + t$ ($33 \le q \le 63$)이면 $s(q)-1 \ge 1$. $P=32$ 중간 장벽이 $30$ 이하 출발을 시간 $512$에 $34 \le 36$으로 누른다 (§10의 열쇠).</li>
</ol>

__SVG_FORWARD_Z36__

<h2>§6. 이진 자리올림 기하학과 여유 (보조정리 4)</h2>
<p>$v_i &gt; i$인 체크포인트에서 최상위 불일치 비트를 $k$라 두면 홀수 $P$에 대해 $C = P\cdot 2^k$, $i = C - u$, $v_i = C + z$ ($1 \le u \le 2^k$, $0 \le z &lt; 2^k$). 거리 $r_i = C - v_i$, $s(P) = s(P-1) + 1$과 보수 항등식으로 다음 세 식이 나온다.</p>
<div class="disp">$$i = C - u,\; v_i = C + z \implies r_{i+1} = k - 2 - s(u - 1) - F(z), \tag{cliff}$$</div>
<div class="disp">$$i = C - u,\; 1 \le r_i \le 2^k \implies r_{i+1} = F(r_i - 1) - s(u - 1), \tag{below}$$</div>
<div class="disp">$$i = C + j \;(0 \le j &lt; 2^k) \implies r_{i+1} = \begin{cases} r_i - k + s(r_i - 1) + s(j) &amp; (r_i &gt; 0), \\ r_i - 1 - s(-r_i) + s(j) &amp; (r_i \le 0). \end{cases} \tag{after}$$</div>

__SVG_CARRY_GEOM__

<p><b>보조정리 4 증명 ($k \ge 9$):</b> $x := \max(0, R-1)$로 두면 $x' = \max(0, \max(k-3, G(x)-1) - s(j))$ ($j = k+15, \dots, 0$). $D = 2^d$, $k \le D+H+3$, $d-2 \le H$이면 항등식 (1)로 $\mathcal{R}_0(H) \le U \implies M \le D+U+1$. 다섯 구간에서 $M + 2\operatorname{bits}(M) + 4 \le 2k$와 $M &lt; 4k$가 즉시 확인된다.</p>
<table class="book">
  <tr><th>$k$ 범위</th><th>사용한 감소 비교 / 분해</th><th>$M$ 상한 및 확인</th></tr>
  <tr><td>$9 \le k \le 19$</td><td>$h \in \{9, 10, 12, 16, 22\}$ 중 최소 $h \ge k$ ($G(h-4) \le h-2$)</td><td>$M \le h - 2$</td></tr>
  <tr><td>$20 \le k \le 52$</td><td>$(H, U) = (17, 24)$, 최소 $D = 2^d \ge k - 20$</td><td>$M \le D + 25$ ($D=1 \implies 26$; 아니면 $2k \ge D+42$)</td></tr>
  <tr><td>$53 \le k \le 103$</td><td>$(H, U) = (36, 61)$, 최소 $D \ge k - 39$</td><td>$M \le D + 62$ ($D=16 \implies 78$; 아니면 $2k \ge D+80$)</td></tr>
  <tr><td>$104 \le k \le 2^{40}$</td><td>$(H, U) = (132, 157)$, 최소 $D \ge k - 135$</td><td>$M \le D + 158$ ($D=1 \implies 159$; 아니면 $2k \ge D+272$)</td></tr>
  <tr><td>$k &gt; 2^{40}$</td><td>$D \in \{2^a, 3\cdot 2^{a-1}\}$ ($D \le 3k/2$), $h = \lfloor \log k \rfloor + 4$, $\mathcal{R}_1(h) \le k/8$ (보조정리 3 포함)</td><td>$M \le 13k/8 + 1$</td></tr>
</table>

<h2>§7. 대각선 복귀 (보조정리 5)와 예외 (6, 1, 0) 배제</h2>
<p>$B = 2^m$ ($m \ge 12$), $0 \le a \le v_a &lt; B$, 그리고 <b>$a \le 56$ 또는 $v_a \ge a + 16$</b>. 체크포인트 시각이 엄밀히 커지는 수열을 만들어 위쪽 탈출($v_i \ge B$)까지 끌고 간다. (보통 체크포인트는 $v_{i+1} = v_i + 1 - s(i) \ge 1$이라 아래로 안 빠진다.)</p>
<ul>
  <li><b>큰 자리올림 ($k \ge 9$, 우선 규칙):</b> $u \le k+16$이고 $v_{i+1} &lt; C$일 때만 중간을 건너뛴다. <b>보조정리 4</b>로 $r_C \le R_*$, 왼쪽 이탈 $&lt; 4k$, 오른쪽 증가도 $(k+21)(k+2) &lt; 2^k$라 $C+5$까지 두 블록 공식이 유효하다.
    $r_C \le 0$이면 <code>C</code>; $r_C &gt; 0$이면 $r_{C+1} \le R_* - k + \operatorname{bits}(M)$.
    여기서 $r_{C+1} &lt; 0$이면 <code>C+1</code>, $r_{C+1} &gt; 0$이면 $r_{C+2} \le R_* - 2k + 2\operatorname{bits}(M) + 1 \le -3$이라 <code>C+2</code>, <b>$r_{C+1} = 0$이면 <code>(after)</code>가 $0 \xrightarrow{s(1)=1} 0 \xrightarrow{s(2)=1} 1 \xrightarrow{s(3)=2} 2 - k \le -7$</b>이라 <code>C+5</code>!</li>
  <li><b>작은 자리올림 ($k \le 8$):</b> $u - 1 &lt; k - 2$라 $k \ge 3$만 문제. $3 \le k \le 5$는 $r_C \le k-2 \implies$ <code>C+1</code>; $k = 7, 8$은 $r_C \le k-1 \implies r_{C+1} \le 1 \implies$ <code>C+5</code>; <b>오직 $k=6, u=1, z=0$일 때만 $r_C = 4$ ($v_C = C - 4$)</b>!</li>
  <li><b>유일 예외 $(6, 1, 0)$ 배제:</b> $C \equiv 64 \pmod{128}$, $D = C - 64$를 빼 지역 좌표 $t \in [0, 128)$로 가면 $v_{64} = 60$. 목표 $y$와 직전 클럭 $t$에 대해 $f := y - 64 + s(t) - 1$이라 두면 원상 $64+a$는 $f=1+F(a)$, $63-a$는 $f=5-F(a)$가 필요하다. §1의 구멍(<code>1, 4, 6</code>) 때문에 8걸음 역추적이 $t = 56$에서 $\varnothing$으로 소멸한다! (또 $a \ge 57 &gt; 56$이면 $v_a \ge a+16 &gt; D+69$라 사슬에 못 든다.)
    따라서 반드시 $e \in [C-8, C-2]$에서 탈출 사건 $v_e \notin [D, D+128),\; D+60 \le v_{e+1} \le D+69$가 발생해야 하며, 세 역할 모두 모순:
    (1) 앞선 우선 규칙 구간 안: 끝점 $f \in [e+1, C-1]$이 $2^9$ 배수에서 $0,1,2,5$ 이내여야 하는데 $f \bmod 128 \in [57, 63]$.
    (2) 앞선 작은 건너뛰기 안: 지연 $e - v_e \le 7$인데 $v_e \ge D+128$이면 음수, $v_e &lt; D$이면 $\ge 56$.
    (3) 검사된 체크포인트: $v_e \ge C+64 \implies C' - v_{e+1} \ge 59 \implies k' \ge 61 \implies C' - e \le k' + 11 \le k' + 16$으로 우선 규칙이 이미 발동해 $C$를 지나쳤어야 함! $\square$</li>
</ul>

__SVG_EXCEPTION_TREE__

<p class="note-sm"><b>여유 16 참고:</b> $(a, v_a) = (57, 69)$(여유 12)는 실제로 $v_{64} = 60 \to v_{994} = -3$으로 추락한다. 수치상 13이 최소처럼 보이나 증명은 없으며, 본문은 넉넉한 16을 쓴다.</p>

<h2>§8. 갇힌 궤도의 끝점 한계 (보조정리 6, 4-블록 불변량)</h2>
<p>$M = 2^k, P = nM$ ($n$ 홀수, 이진 전개에 <b><code>00</code> 없음</b>)일 때 $[P, P+M] \subseteq [B/2, B] \implies v_{P+M} \le P + 3M/4$를 $k \ge 11$ 귀납법으로 보인다.</p>
<ol>
  <li><b>$G(P - 1) = P - 1 + s(n) - 1 + k$:</b> 앞선 블록 $n-d$ ($d \ge 2$)에서 $\ell = \lceil \log(d+1) \rceil$이라 두면 <code>00</code>이 없어 상위 접두사가 $1$ 줄어도 끝이 <code>1</code> 또는 <code>10</code>이라 자릿수 합이 늘지 않는다. 따라서 $s(n-d) \le s(n) + \ell$이고 $(d-1)M \ge \ell + 1$이 간격을 막는다.</li>
  <li><b>기저 ($11 \le k \le 14$) — $v_{P+M} \le P + 13$:</b> $[P, P+M)$에서 $v_i &lt; i$ (예외 탈출 $e$가 위로는 $v_e &lt; e+16$, 아래로는 $v_{e+1} \le D+k &lt; D+60$에 막힘). $z_j = v_{P+j} - P$에서 $z_{13} \le 12$, 다음 비용 <code>s(13,14,15)=3,3,4</code>로 $z_{16} \le 11$.
    이제 $j = 4q + t$ ($q \ge 4$), $a = s(q) - 1$, $x_t = z_{4q+t}$로 묶으면 $x_{t+1} = F(x_t) - a - s(t)$ ($x_t \ge 0$), $\le 12 - a - s(t)$ ($x_t &lt; 0$).
    <b>$F$는 <code>13, 15, 18</code>을 건너뛰고 <code>16</code>의 원상은 <code>13</code>뿐</b>이므로:
    $a=0$($x_0 \le 13 \to x_4 \le 17$), $a=1$($17 \to 17$), $a=2$($17 \to 13$), $a=3$($17 \to 9$), $a \ge 4$($17 \to 8$).
    그런데 $a = 0$은 오직 $q = 2^r$에서만 일어나며 직전 $q - 1 = 2^r - 1$ ($r \ge 3$)은 항상 $s(q-1) \ge 3$ ($a \ge 2$)! 따라서 <b>언제나 $\le 13$이 공급되고</b> 끝점 $q = M/4$도 2의 거듭제곱이라 <b>$v_{P+M} \le P + 13$</b> ($B = 4096 \implies \mathbf{2061}$)!</li>
  <li><b>귀납 단계 ($k \ge 15$):</b> $D = P + M/2$. $[P+M/4, D]$의 접두사 <code>4n+1</code>은 끝에 <code>01</code>을 붙여 여전히 <code>00</code> 없음! 귀납 가정 후 첫 교차 초과분 $\le k-2$. $15 \le k \le 38$은 $j \ge 512$, 초과분 $\le 36 \implies$ §5로 $P+M/2+68$. $k \ge 39$는 간격 $\ge M/16$이라 일반 바닥($64$ 또는 $2^p, p=\lceil \log(k+2)\rceil$)이 끝점을 $P + 3M/4$ 아래로 묶는다. 마지막에 $P = M = B/2, n = 1$을 넣으면 $v_B \le 7B/8$. $\square$</li>
</ol>

__SVG_FOUR_BLOCK__

<h2>§§9–12. 명제 7 (부호 재귀 강하) 완전 증명</h2>
<p>$K = K_r = 2^k$ ($k = K_{r-1} + 1$, 첫 스케일 $k=12, K=4096$), $U = 2^{K/2}$, $e \in \{0, 1\}$.</p>

<div class="box insight">
  <div class="box-title">왜 $e = 0$과 $e = 1$을 둘 다 증명하는가?</div>
  §13의 세 번째 구간은 음수 가지 비용이 $s(t)$라 <b>$e = 1$</b>이 필요하다. 그런데 §12 강하에서 $K$ 안쪽에 나타나는 작은 복사본은 항상 <b>$e = 0$</b>이다! 그래서 $P_0(K_{r-1})$ 하나만 가정해도 $P_0(K_r)$와 $P_1(K_r)$가 동시에 나온다.
</div>

<ul>
  <li><b>§9 초기 감속과 최상위 비트:</b> 첫 $2^{K/8}$스텝에서 $s(t-1) \ge 3K/8$, $s(t-1+e) \le K/2$, 상태 자릿수 합 $&lt; K/4$. 따라서 $y \ge K$는 매 스텝 $\ge K/8$ 감소, $y &lt; 0$은 $\ge K/4$ 증가 → 소요 스텝 $\le 161 + 4(8K)^{10}/K &lt; 2^{K/8}$ 안에 $[-K/2, K)$ 진입 ($-K/2$ 영구 유지). $t &gt; K/2$에서는 최상위 비트를 떼어 내 $k=12$는 §3.1 변형으로 <b>$z \le 14$</b>, $k = 2^u+1 \ge 4097$은 $\mathcal{R}_1(u)$로 <b>$z \le B_k = 3\cdot 2^{u-1}$</b>.</li>
  <li><b>§10 두 연속 구간 ($t = 3K - n,\; 2K - n$):</b> 여좌표 $v = K - 1 - y$에서 내부는 정확히 <code>(diag)</code>. 첫 구간 끝은 보조정리 6으로 $v \le 7K/8$ ($k=12$는 $v \le 2061$). 둘째 구간 세 출발 케이스:
    (1) <i>내부 출발:</i> $k \ge 4097$은 보조정리 5로 $n \ge J$에 $v \ge K$. $k=12$는 $P=2048, b_0=13$, $\sum_{n=0}^{263} s(n) = 1044$와 첫 $16, 32, 64$스텝 절약을 빼면 <b>$b_{264} \le 13 + 12\cdot 264 - 1044 - (64+32+16) = 2025 &lt; 2048$</b>!
    (2) <i>$y = -1$:</i> 1스텝 뒤 $1 \le v_1 \le k+1$.
    (3) <i>$y \ge K$:</i> $k=12$는 $z \le 14 \to z_1 \le 5 \to z_2 \le -4$ (최대 2스텝 진입; 큰 스케일도 $z_2 \le -3$). 유일한 아래 진입 $(1, 0)$도 클럭 <code>3</code>에서 $v_5 = k - 2 \ge 5$! 모두 시각 5 이내에 $v \le k+1$ → 보조정리 5 → $t = K$에서 $y = -1$ 또는 $w \le 36$ ($H^3$).</li>
  <li><b>§11 기저 $K_1 = 4096$ (5단계 합류):</b> $t = 4096 - n$, $z = y - 4096$에서
    $z' = F(z)+s(n)-11$ ($z \ge 0$), $s(n)-1-F(-1-z)$ ($z &lt; 0$).
    (1) <i>아래 압축 ($n = 1792..1919$):</i> $\sum s(n) = 832$. 계속 $w \ge 9$이면 총 변화 $\le 128(6-3)-448 = -64$ (불가!). 한 번 $w \le 8$이면 $G(8)=10$으로 영구 유지.
    (2) <i>위 압축 ($n = 1920..1929$):</i> $s(1920+i)=4+s(i) \in [4,7]$이라 $w \le 8$ 유지. $\sum_{i=0}^{8} s(i) = 13$이므로 $9 \le z \le 14$에서 9스텝 합계 변화 $\le 9(3+4-11)+13 = -23 \implies z \le 8$ 도달(한 번 진입 시 $G(8)+7-11 = 6 \le 8$ 유지). 마지막 <code>s(1929)=6</code>에서 <b>$-5 \le z_{1930} \le 5$</b>!
    (3) <i>5단계 동기화 ($n = 1930..1934$):</i> $1930 = 8\cdot 241 + 2$ ($s(241)=5$) → 다섯 비용 <b><code>6, 7, 6, 7, 7</code></b> → <b>$(S, T, S, T, T)$</b> → <b>보조정리 1</b>로 $z_{1935} = 1$, 즉 <b>시각 $t = 2161$에 모든 궤도가 $y = 4097$</b>! $P_0(4096), P_1(4096)$ 동시 완료!</li>
  <li><b>§12 정확 강하 ($k \ge 4097$):</b> $t = K - n$에서 $0 \le y &lt; 2K$ 동안 보수 공식 $s(K-1-w)=k-s(w)$로 <b>$e$가 완전히 사라진다</b>! $w = -1 - z$는 §5(바닥 $H^3$)로 $w \le H^9 &lt; K$, 위쪽은 §9로 $z \le B_k &lt; K$. 이제 $D := k - 1 = K_{r-1}$로 놓고 하위 구간 $t = K/2 + u$ ($u = 2^{D/2}, \dots, 1$)만 잘라내면, $s(t-1)=1+s(u-1)$ 덕분에 위 식이 정확히 <b><code>(rule)</code>의 $(D, z, u, e=0)$</b>이며 $-(8D)^{10} \le -1-H^9 \le z \le \frac{3}{2}D \le 20D$! 귀납 가정 $P_0(D)$가 $P_0(K)$와 $P_1(K)$를 동시에 완성한다. $\square$</li>
</ul>

__SVG_BASE_TIMELINE__

<!-- ====================================================================== -->
<div class="part-banner"><span class="part-tag">PART 3</span>확장, 검증 기록, 타 진법 전망</div>

<h2>§14. 정량적 따름정리 (명제 8, 고정 drift $b$)</h2>
<div class="thm">
  <span class="thm-head">명제 8 (정량 합류 한계).</span>
  고정된 정수 $b \ge 0$과 충분히 큰 $X$에 대해, $T_b(x) = F(x) + b$의 $[1, X]$ 출발 궤도가 공유하는 점 $J_X$가 존재하며
  $$X \le J_X \le X + O_b\!\left(\frac{X\log\log X}{\sqrt{\log X}}\right).$$
</div>
<p>$M = \lceil \log X \rceil$, $4A \le M &lt; 4\cdot 2^{2A}$인 가장 큰 $h = K_r$ ($r \ge 4, A = 2^h$), $c = A-h-1$, $p = c-b-3$, $L = M-p$, $P = \lceil X/2^L \rceil$, $Y = P2^L$, $d = b+s(P)$, $E = 2A+3$, $D = A+2h$, $w = c-d-3$으로 놓고
$N' := Y + 2^E + 2^D + (4(2^w-1)+1)A^2$를 잡는다. 비트 자리가 겹치지 않고 각 문턱 overshoot이 다음 간격보다 작아 유효 접두사 합이 $(c, c, c+1)$이 되며, §13이 그대로 적용되어 $J_X - X &lt; 2^{L+1} \le 4X\cdot 2^{-p}$ ($2^{-p}=2^{b+4}A2^{-A}$, $A &gt; (\log M - 2)/2$)에서 위 점근 한계가 나온다. <i>(현재 <code>lean/</code> 범위 밖.)</i></p>

<h2>§15. round 1 → 2 → 3 진화사와 Lean 4.19.0 대응표</h2>

__SVG_EVOLUTION__

<table class="book">
  <tr><th>항목</th><th>원문 (<code>K₀=1024</code>)</th><th>1차 개정 (<code>K₀=64</code>)</th><th>2차 개정 (<code>K₀=2¹⁴</code>)</th><th>현행 round 3 (<code>K₀=2¹²</code>)</th></tr>
  <tr><td>감소 비교 전이</td><td>함수표 5개 (<code>native_decide</code>)</td><td>768</td><td>24</td><td><b>§§3–4 (장벽+계수 올리기)</b></td></tr>
  <tr><td>증가 비교 전이</td><td>표 14개</td><td>640</td><td>48</td><td><b>§5 (중간 장벽)</b></td></tr>
  <tr><td>국소 합류 전이</td><td>12,289개 상태 전파</td><td>1,139</td><td>46</td><td><b>§§1, 11 (5단계 항등식)</b></td></tr>
</table>

<table class="book">
  <tr><th>역할</th><th><code>lean/</code> 모듈</th><th>핵심 선언</th></tr>
  <tr><td>큰 바닥 감소 한계 (§4)</td><td><code>DRCompare.lean</code></td><td><code>revlem_large</code></td></tr>
  <tr><td>증가 클럭 비교 (§5)</td><td><code>DRCap.lean</code> / <code>DRFwd.lean</code></td><td><code>asc</code>, <code>fwd36</code></td></tr>
  <tr><td>자리올림 여유 (§6)</td><td><code>DRCarry.lean</code></td><td><code>carry_gap</code></td></tr>
  <tr><td>대각선 복귀 (§7)</td><td><code>DRReturn.lean</code> / <code>DRShort.lean</code></td><td><code>return_core</code></td></tr>
  <tr><td>끝점 한계 (§8)</td><td><code>DRMid.lean</code></td><td><code>cap_of</code>, <code>cap_4096</code></td></tr>
  <tr><td>기저 $P_0(4096)$ (§11)</td><td><code>DRBaseHand.lean</code> / <code>DRBase.lean</code></td><td><code>R3.at1930</code>, <code>base_4096</code></td></tr>
  <tr><td>강하 창 (§§9–12)</td><td><code>DRDescent.lean</code> / <code>DRSigned.lean</code></td><td><code>signed_window</code></td></tr>
  <tr><td>앞 두 구간 (§13.1)</td><td><code>DRTwo.lean</code></td><td><code>two_common</code></td></tr>
  <tr><td>공통점 &amp; 최종 정리 (§13.2)</td><td><code>DRCand.lean</code> / <code>Main.lean</code></td><td><code>common_point</code>, <code>A096303.statement</code></td></tr>
</table>

<div class="box insight">
  <div class="box-title">논문 이후 동기화 메모 &amp; 검증 요약</div>
  <code>A096303_research.tex</code> §15.2 본문은 커밋 <code>becabfa</code>(<code>base_4096</code>이 $t=8192$에서 $4130$으로 합류) 기준이나, 현재 <code>lean/</code> HEAD(<code>9522e7d</code>)는 기저까지 <b>round 3 §§10–11(<code>R3.at1930</code> → $t=2161, y=4097$)</b>로 교체 완료되어 있다. <code>A096303.statement</code> 의존 공리는 <code>[propext, Classical.choice, Quot.sound]</code>뿐이며 <code>sorry</code>·<code>native_decide</code>가 0건이다. (<code>DRBaseHand.lean</code>의 <code>abs_ok</code>, <code>abs_end</code>는 <code>decide +kernel</code> + <code>maxRecDepth 100000</code> 사용.)
</div>

<h2>§16. 짧은 전망: 다른 진법으로 가면 무엇이 달라지는가</h2>
<p>$b$진법 자릿수 합 $s_b$, $F_b(x)=x+s_b(x)$, $b-1=2^a m$ ($m$ 홀수)이면 모든 자리 값이 $\bmod(b-1)$에서 $1$이므로 $F_b^i(x) \equiv 2^i x \pmod{b-1}$. 따라서 두 강이 만나려면 $\bmod m$에서 같은 2배 순환에 속해야 한다. 순환 개수는 $C(b) = \sum_{d \mid m} \varphi(d)/\operatorname{ord}_d(2)$이며 보편 합류($C(b)=1$)는 <b>$b = 2^a + 1$ ($2, 3, 5, 9, \dots$)에서만</b> 가능하다.</p>
<p><b>2진법 논증이 그대로 안 넘어가는 결정적 이유:</b> $n$ 끝에 $b-1$이 $t$개 이어지면 $s_b(n+1) - s_b(n) = 1 - (b-1)t$인데, <b>$b &gt; 2$이면 이 값이 절대 $0$이 되지 않는다.</b> 그래서 §13의 "(c, c) 두 연속 구간"이 3진법에서조차 직접 대응물이 없으며, 현재 <code>generalization/</code>에서 별도 아이디어로 3·5·9·4진법을 공략 중이다.</p>
"""


def render_body() -> str:
    replacements = {
        "__SVG_F_VS_G__": svg_F_vs_G(),
        "__SVG_DIAG_ORBITS__": svg_diag_orbits(),
        "__SVG_ARCH__": svg_architecture(),
        "__SVG_THREE_INTERVALS__": svg_three_intervals(),
        "__SVG_FIVE_STEP__": svg_five_step(),
        "__SVG_BARRIER_R0__": svg_barrier_R0(),
        "__SVG_FORWARD_Z36__": svg_forward_Z36(),
        "__SVG_CARRY_GEOM__": svg_carry_geom(),
        "__SVG_EXCEPTION_TREE__": svg_exception_tree(),
        "__SVG_FOUR_BLOCK__": svg_four_block(),
        "__SVG_BASE_TIMELINE__": svg_base_timeline(),
        "__SVG_EVOLUTION__": svg_evolution_and_bases(),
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
<title>이진 디지털 강(OEIS A096303) 증명 동반 해설서</title>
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
    content: "OEIS A096303 증명 동반 해설서";
    font-family: 'Malgun Gothic', sans-serif;
    font-size: 7.4pt;
    color: {MUTED};
  }}
  @top-right {{
    content: "Based on A096303_research.tex (round 3)";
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
  line-height: 1.58;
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
  font-size: 20pt;
  line-height: 1.24;
  margin: 0 0 6px 0;
  color: {INK};
}}
header.cover .subtitle {{
  font-size: 10pt;
  color: {MUTED};
  margin: 0 0 8px 0;
}}
header.cover .meta {{
  display: flex;
  flex-wrap: wrap;
  gap: 14px;
  font-size: 8pt;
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
  font-size: 7.9pt;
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
  font-size: 12.2pt;
  font-weight: 700;
  color: {INK};
  margin: 18px 0 7px 0;
  padding-bottom: 3px;
  border-bottom: 1.2pt solid {TEAL};
  break-after: avoid;
}}
h3 {{
  font-size: 10pt;
  font-weight: 700;
  color: {TEAL};
  margin: 11px 0 4px 0;
  break-after: avoid;
}}
p {{ margin: 0 0 6.5px 0; text-align: justify; }}
ul, ol {{ margin: 4px 0 8px 0; padding-left: 19px; }}
li {{ margin-bottom: 3.5px; }}
.disp {{
  text-align: center;
  margin: 6px 0;
  break-inside: avoid;
}}
.katex-display {{ margin: 0.28em 0 !important; }}
.katex {{ font-size: 0.96em !important; }}
.thm {{
  background: {INK_LIGHT};
  border-left: 3pt solid {INK};
  padding: 7px 11px;
  margin: 9px 0;
  border-radius: 0 4px 4px 0;
  break-inside: avoid;
}}
.thm-head {{
  font-weight: 700;
  color: {INK};
  margin-right: 4px;
}}
.box {{
  border-radius: 0 4px 4px 0;
  padding: 7px 11px;
  margin: 9px 0;
  font-size: 8.65pt;
  line-height: 1.52;
  break-inside: avoid;
}}
.box-title {{
  font-weight: 700;
  font-size: 8.55pt;
  margin-bottom: 3px;
}}
.box.naive {{
  background: {ROSE_LIGHT};
  border-left: 3pt solid {ROSE};
}}
.box.naive .box-title {{ color: {ROSE}; }}
.box.insight {{
  background: {TEAL_LIGHT};
  border-left: 3pt solid {TEAL};
}}
.box.insight .box-title {{ color: {TEAL}; }}
.box.const {{
  background: {AMBER_LIGHT};
  border-left: 3pt solid {AMBER};
}}
.box.const .box-title {{ color: {AMBER}; }}
table.book {{
  width: 100%;
  border-collapse: collapse;
  font-size: 8.2pt;
  margin: 8px 0 10px 0;
  border-top: 1.2pt solid {INK};
  border-bottom: 1.2pt solid {INK};
  break-inside: avoid;
}}
table.book th {{
  background: {BG};
  color: {INK};
  font-weight: 700;
  padding: 4.5px 7px;
  border-bottom: 0.7pt solid {SLATE};
  text-align: left;
}}
table.book td {{
  padding: 3.8px 7px;
  border-bottom: 0.4pt solid #E2E8F0;
  vertical-align: top;
}}
table.book td.accent-cell {{ color: {ROSE}; }}
figure.fig {{
  margin: 10px 0 11px 0;
  padding: 8px 8px 6px 8px;
  border: 0.7pt solid {BORDER};
  border-radius: 5px;
  background: #FFFFFF;
  break-inside: avoid;
}}
figure.fig figcaption {{
  font-size: 7.75pt;
  color: {MUTED};
  line-height: 1.44;
  margin-top: 5px;
  padding-top: 4px;
  border-top: 0.5pt solid #E2E8F0;
}}
figure.fig .fig-lbl {{
  font-weight: 700;
  color: {INK};
}}
code {{
  font-family: 'Consolas', 'Courier New', monospace;
  font-size: 8.1pt;
  background: #F1F5F9;
  padding: 0.5px 3px;
  border-radius: 2px;
  color: {INK};
}}
.note-sm {{
  font-size: 8.2pt;
  color: {MUTED};
  background: {BG};
  padding: 5px 9px;
  border-radius: 4px;
  border: 0.6pt solid {BORDER};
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
