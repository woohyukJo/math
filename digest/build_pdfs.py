# -*- coding: utf-8 -*-
"""Generate publication-quality illustrated study-note PDFs for A096303
Digest 2 (intuition summary) and Digest 3 (complete compressed proof)
using pure Python SVGs + HTML/CSS + headless Google Chrome.
"""
from __future__ import annotations

import html
import math
import subprocess
from itertools import accumulate
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "_build"
BUILD.mkdir(exist_ok=True)
CHROME = Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe")

# ---------------------------------------------------------------------------
# Exact math helpers for data-driven SVGs
# ---------------------------------------------------------------------------

def s2(n: int) -> int:
    return n.bit_count()

def F(x: int) -> int:
    return x + s2(x)

def G_table(N: int) -> list[int]:
    return list(accumulate(map(F, range(N + 1)), max))

def svg_wrap(w: int, h: int, inner: str, cls: str = "diagram", view_extra: str = "") -> str:
    return (
        f'<svg class="{cls}" viewBox="0 0 {w} {h}" width="100%" '
        f'xmlns="http://www.w3.org/2000/svg" {view_extra}>{inner}</svg>'
    )

# ---------------------------------------------------------------------------
# Palette ("과탑의 굿노트 / 학술 매거진" warm-editorial palette)
# ---------------------------------------------------------------------------
INK = "#1C2434"
MUTED = "#5A6577"
LINE = "#D7DEE8"
BG_SOFT = "#F6F8FB"
CREAM = "#FBF8F1"
TEAL = "#0F766E"
TEAL_LIGHT = "#CCFBF1"
TEAL_MID = "#14B8A6"
INDIGO = "#3730A3"
INDIGO_LIGHT = "#E0E7FF"
INDIGO_MID = "#6366F1"
CORAL = "#C2410C"
CORAL_LIGHT = "#FFEDD5"
ROSE = "#BE123C"
ROSE_LIGHT = "#FFE4E6"
AMBER = "#B45309"
AMBER_LIGHT = "#FEF3C7"
SAGE = "#15803D"
SAGE_LIGHT = "#DCFCE7"
SLATE = "#334155"

# ---------------------------------------------------------------------------
# Data-driven SVG generators
# ---------------------------------------------------------------------------

def svg_river_merge() -> str:
    """Actual orbits of F(x)=x+s(x) showing rich tributaries merging onto river 1."""
    def seq_to(start: int, stop: int = 44) -> list[int]:
        out = [start]
        c = start
        while c < stop:
            c = F(c)
            out.append(c)
        return out

    r1_seq = seq_to(1, 44)
    r1_set = set(r1_seq)

    W, H = 680, 178
    ml, mr, mt, mb = 30, 22, 26, 28
    xmin, xmax = 0, 46

    def sx(v: int) -> float:
        return ml + (v - xmin) / (xmax - xmin) * (W - ml - mr)

    orbit_defs = [
        (6,  INDIGO_MID, 38.0,  "6의 궤도 (→14)"),
        (21, CORAL,      38.0,  "21의 궤도 (→38)"),
        (13, AMBER,      128.0, "13의 궤도 (→17)"),
        (18, ROSE,       138.0, "18의 궤도 (→22)"),
        (23, "#7C3AED",  120.0, "23의 궤도 (→31)"),
        (1,  TEAL,       88.0,  "1의 궤도 (중심 강)"),
    ]
    pos_y: dict[int, float] = {v: 88.0 for v in r1_set if v <= xmax}
    for s0, col, base_y, _ in orbit_defs:
        if s0 == 1:
            continue
        sq = seq_to(s0, xmax)
        # find merge index
        m_idx = next((i for i, v in enumerate(sq) if v in r1_set), len(sq))
        for idx, v in enumerate(sq[:m_idx]):
            if v <= xmax and v not in pos_y:
                # gently drift toward center river right before meeting
                t = max(0.0, (idx - max(0, m_idx - 2)) / 2.5)
                pos_y[v] = base_y * (1 - 0.32 * t) + 88.0 * (0.32 * t)

    lines = []
    for gx in range(0, 46, 5):
        x = sx(gx)
        lines.append(f'<line x1="{x:.1f}" y1="{mt}" x2="{x:.1f}" y2="{H-mb}" stroke="#E6ECF3" stroke-width="1"/>')
        lines.append(f'<text x="{x:.1f}" y="{H-mb+14}" text-anchor="middle" font-size="8.6" fill="{MUTED}">{gx}</text>')

    drawn_edges = set()
    merge_pts = set()
    for s0, col, base_y, _ in orbit_defs:
        sq = seq_to(s0, xmax)
        for a, b in zip(sq, sq[1:]):
            if b > xmax:
                continue
            if (a, b) in drawn_edges:
                continue
            drawn_edges.add((a, b))
            if s0 != 1 and a not in r1_set and b in r1_set:
                merge_pts.add(b)
            x1, y1 = sx(a), pos_y.get(a, base_y)
            x2, y2 = sx(b), pos_y.get(b, base_y)
            mx = (x1 + x2) / 2
            sw = 3.0 if (a in r1_set and b in r1_set) else 1.9
            op = 0.96 if (a in r1_set and b in r1_set) else 0.86
            lines.append(
                f'<path d="M {x1:.1f} {y1:.1f} C {mx:.1f} {y1:.1f}, {mx:.1f} {y2:.1f}, {x2:.1f} {y2:.1f}" '
                f'fill="none" stroke="{col}" stroke-width="{sw}" stroke-opacity="{op}" stroke-linecap="round"/>'
            )

    for v, py in sorted(pos_y.items()):
        px = sx(v)
        if v in merge_pts:
            lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="5.6" fill="#fff" stroke="{TEAL}" stroke-width="2.4"/>')
            lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="2.2" fill="{CORAL}"/>')
            dy = -9 if v in (14, 22, 38) else 15
            lines.append(f'<text x="{px:.1f}" y="{py+dy:.1f}" text-anchor="middle" font-size="8.2" font-weight="700" fill="{TEAL}">{v}</text>')
        elif v in r1_set:
            lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="3.4" fill="{TEAL}"/>')
            if v in (1, 3, 7, 10, 19, 25, 28, 36, 41, 44):
                lines.append(f'<text x="{px:.1f}" y="{py+14:.1f}" text-anchor="middle" font-size="7.6" fill="{TEAL}" font-weight="600">{v}</text>')
        else:
            lines.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="3.0" fill="#fff" stroke="{SLATE}" stroke-width="1.3"/>')
            dy = -7 if py < 88 else 12
            lines.append(f'<text x="{px:.1f}" y="{py+dy:.1f}" text-anchor="middle" font-size="7.3" fill="{SLATE}">{v}</text>')

    lx = ml
    for col, lab, dx in [
        (TEAL, "1 (중심 강)", 68),
        (INDIGO_MID, "6→14", 46),
        (AMBER, "13→17", 50),
        (ROSE, "18→22", 50),
        ("#7C3AED", "23→31", 50),
        (CORAL, "21→38", 50),
    ]:
        lines.append(f'<circle cx="{lx+4}" cy="12" r="3.4" fill="{col}"/>')
        lines.append(f'<text x="{lx+11}" y="15.2" font-size="8.3" font-weight="600" fill="{INK}">{lab}</text>')
        lx += dx
    lines.append(f'<circle cx="{lx+5}" cy="12" r="4.5" fill="#fff" stroke="{TEAL}" stroke-width="1.8"/><circle cx="{lx+5}" cy="12" r="1.8" fill="{CORAL}"/>')
    lines.append(f'<text x="{lx+14}" y="15.2" font-size="8.3" fill="{INK}">합류점</text>')
    lines.append(f'<text x="{W/2:.1f}" y="{H-4}" text-anchor="middle" font-size="8.4" fill="{MUTED}">실제 F(x) = x + s(x) 지류 합류도 (서로 다른 시각에 같은 숫자에서 합류)</text>')
    return svg_wrap(W, H, "".join(lines))


def svg_F_vs_G() -> str:
    """Real plot of F(x) and G(x) for x=0..23 highlighting non-monotonicity and pivot P=16."""
    N = 23
    fs = [F(x) for x in range(N + 1)]
    gs = list(accumulate(fs, max))
    W, H = 680, 215
    ml, mr, mt, mb = 44, 24, 24, 34
    ymax = 34

    def sx(x: float) -> float:
        return ml + x / N * (W - ml - mr)
    def sy(y: float) -> float:
        return H - mb - y / ymax * (H - mt - mb)

    out = []
    # Highlight pivot region x >= 16
    px16 = sx(16)
    out.append(f'<rect x="{px16:.1f}" y="{mt}" width="{W-mr-px16:.1f}" height="{H-mt-mb}" fill="{INDIGO_LIGHT}" opacity="0.45"/>')
    out.append(f'<line x1="{px16:.1f}" y1="{mt}" x2="{px16:.1f}" y2="{H-mb}" stroke="{INDIGO_MID}" stroke-width="1.3" stroke-dasharray="4,3"/>')
    out.append(f'<rect x="{px16+10:.1f}" y="{mt+4}" width="160" height="27" rx="5" fill="#EEF2FF" fill-opacity="0.93" stroke="{INDIGO_MID}" stroke-width="0.6"/>')
    out.append(f'<text x="{px16+90:.1f}" y="{mt+15}" text-anchor="middle" font-size="8.6" font-weight="700" fill="{INDIGO}">P = 16 이후 구간</text>')
    out.append(f'<text x="{px16+90:.1f}" y="{mt+26}" text-anchor="middle" font-size="7.8" fill="{INDIGO}">G(16+z) = max(G(15), 17+G(z))</text>')

    # Grid
    for gy in range(0, 35, 5):
        y = sy(gy)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-mr}" y2="{y:.1f}" stroke="#E6ECF3" stroke-width="1"/>')
        out.append(f'<text x="{ml-7}" y="{y+3:.1f}" text-anchor="end" font-size="9" fill="{MUTED}">{gy}</text>')
    for gx in range(0, N + 1, 2):
        x = sx(gx)
        out.append(f'<text x="{x:.1f}" y="{H-mb+14}" text-anchor="middle" font-size="9" fill="{MUTED}">{gx}</text>')

    # Step path for G(x)
    g_d = [f"M {sx(0):.1f} {sy(gs[0]):.1f}"]
    for i in range(1, N + 1):
        g_d.append(f"L {sx(i):.1f} {sy(gs[i-1]):.1f}")
        g_d.append(f"L {sx(i):.1f} {sy(gs[i]):.1f}")
    out.append(f'<path d="{" ".join(g_d)}" fill="none" stroke="{TEAL}" stroke-width="2.6" stroke-linejoin="round"/>')

    # Polyline for F(x)
    f_pts = " ".join(f"{sx(i):.1f},{sy(fs[i]):.1f}" for i in range(N + 1))
    out.append(f'<polyline points="{f_pts}" fill="none" stroke="{CORAL}" stroke-width="1.8" stroke-opacity="0.9"/>')

    # Highlight drops (F(7)=10 > F(8)=9, F(15)=19 > F(16)=17)
    for a, b, dy_lab in [(7, 8, -14), (15, 16, -15)]:
        x1, y1 = sx(a), sy(fs[a])
        x2, y2 = sx(b), sy(fs[b])
        out.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{ROSE}" stroke-width="2.8"/>')
        out.append(f'<circle cx="{x1:.1f}" cy="{y1:.1f}" r="4" fill="{ROSE}"/>')
        out.append(f'<circle cx="{x2:.1f}" cy="{y2:.1f}" r="4" fill="#fff" stroke="{ROSE}" stroke-width="2"/>')
        out.append(
            f'<text x="{(x1+x2)/2:.1f}" y="{min(y1,y2)+dy_lab:.1f}" text-anchor="middle" '
            f'font-size="8.4" font-weight="700" fill="{ROSE}">F({a})={fs[a]} &gt; F({b})={fs[b]}</text>'
        )

    # Dots
    for i in range(N + 1):
        out.append(f'<circle cx="{sx(i):.1f}" cy="{sy(fs[i]):.1f}" r="2.2" fill="{CORAL}"/>')

    # Legend
    out.append(f'<line x1="{ml}" y1="12" x2="{ml+20}" y2="12" stroke="{CORAL}" stroke-width="2"/>')
    out.append(f'<text x="{ml+26}" y="15" font-size="9.2" fill="{INK}">F(x) = x + s(x) (비단조)</text>')
    out.append(f'<line x1="{ml+158}" y1="12" x2="{ml+178}" y2="12" stroke="{TEAL}" stroke-width="2.8"/>')
    out.append(f'<text x="{ml+184}" y="15" font-size="9.2" fill="{INK}">G(x) = max<tspan dy="2.5" font-size="6.8">u≤x</tspan><tspan dy="-2.5"> F(u) (단조 상계)</tspan></text>')
    out.append(f'<text x="{W/2:.1f}" y="{H-5}" text-anchor="middle" font-size="9.2" fill="{MUTED}">x (2의 거듭제곱 경계마다 s(x)가 급감해 F가 꺾임 → 반드시 G로 비교)</text>')
    return svg_wrap(W, H, "".join(out))


def svg_architecture() -> str:
    """Crisp color-coded proof dependency map."""
    W, H = 680, 312
    out = [
        '<defs>'
        f'<marker id="arr" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="#64748B"/></marker>'
        f'<marker id="arrT" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="{TEAL}"/></marker>'
        '</defs>'
    ]

    def box(x, y, w, h, title, sub, fill, stroke, tcol=INK):
        return (
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="9" fill="{fill}" stroke="{stroke}" stroke-width="1.6"/>'
            f'<text x="{x+w/2}" y="{y+h/2-4}" text-anchor="middle" font-size="10.2" font-weight="700" fill="{tcol}">{title}</text>'
            f'<text x="{x+w/2}" y="{y+h/2+10}" text-anchor="middle" font-size="8.2" fill="{MUTED}">{sub}</text>'
        )

    def arrow(x1, y1, x2, y2, col="#64748B", m="arr"):
        mx = (x1 + x2) / 2
        my = (y1 + y2) / 2
        if abs(y2 - y1) > 10:
            return f'<path d="M {x1} {y1} C {x1} {my}, {x2} {my}, {x2} {y2}" fill="none" stroke="{col}" stroke-width="1.35" marker-end="url(#{m})"/>'
        return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{col}" stroke-width="1.35" marker-end="url(#{m})"/>'

    # Layer labels on left
    layers = [
        (26, "L0\n유한 입력"),
        (92, "L1\n비교 엔진"),
        (158, "L2\n대각선 제어"),
        (224, "L3\n하강·이식"),
        (286, "결론"),
    ]
    for ly, lab in layers:
        parts = lab.split("\n")
        out.append(f'<text x="12" y="{ly}" font-size="8.2" font-weight="700" fill="{MUTED}">{parts[0]}</text>')
        if len(parts) > 1:
            out.append(f'<text x="12" y="{ly+11}" font-size="7.5" fill="{MUTED}">{parts[1]}</text>')

    # Layer 0: Finite checks
    out.append(box(64, 10, 596, 40, "유한 검사 7종 (verify.py · 매개변수 r과 완전히 독립)", "reverse(5표)  ·  forward(14건)  ·  carry(32..4095)  ·  short(3,041건+역상)  ·  cap(16,17)  ·  early(21건)  ·  base({962})", BG_SOFT, "#94A3B8"))

    # Layer 1: Comparison engines
    out.append(box(64, 68, 185, 41, "보조정리 2 (역순 비교)", "R_b(H) ≤ 2^(H/4), 표 5건", INDIGO_LIGHT, INDIGO_MID, INDIGO))
    out.append(box(270, 68, 185, 41, "보조정리 3 (정방향 비교)", "Z_i ≤ H³ + 늦은 진입 복귀", INDIGO_LIGHT, INDIGO_MID, INDIGO))
    out.append(box(476, 68, 184, 41, "보조정리 6 (특수 바닥)", "R₁(k)≤1.8k, R₁(2k)≤12k", INDIGO_LIGHT, INDIGO_MID, INDIGO))

    # Layer 2: Diagonal control
    out.append(box(118, 134, 224, 41, "보조정리 4 (대각선 복귀)", "a≤56 또는 여유≥16 → 상단 탈출", AMBER_LIGHT, AMBER, AMBER))
    out.append(box(384, 134, 224, 41, "보조정리 5 (구간 억제)", "[B/2, B] 갇힘 → v_B ≤ 7B/8", AMBER_LIGHT, AMBER, AMBER))

    # Layer 3: Descent & Embedding
    out.append(box(68, 198, 270, 41, "명제 7 (부호 점화식 하강)", "P₀(K_r) ⇒ P₀(K_{r+1}) ∧ P₁(K_{r+1})", CORAL_LIGHT, CORAL, CORAL))
    out.append(box(380, 198, 280, 41, "5절 임베딩 (세 블록 c, c, c+1)", "띠 band 도달 + 셋째 블록 P₁(h) 합류", CORAL_LIGHT, CORAL, CORAL))

    # Conclusions
    out.append(box(110, 260, 225, 41, "정리 1 (A096303 주정리)", "∀x≥1, ∃i,j, F^i(x) = F^j(1)", TEAL_LIGHT, TEAL, TEAL))
    out.append(box(378, 260, 250, 41, "명제 8 (정량적 상계)", "J_X ≤ X + O_b(X loglog X / √log X)", SAGE_LIGHT, SAGE, SAGE))

    # Arrows
    out.append(arrow(156, 50, 156, 68))
    out.append(arrow(362, 50, 362, 68))
    out.append(f'<path d="M 156 68 C 156 54, 568 54, 568 68" fill="none" stroke="{INDIGO_MID}" stroke-width="1.25" stroke-dasharray="4,2" marker-end="url(#arr)"/>')

    out.append(arrow(160, 109, 205, 134))
    out.append(arrow(362, 109, 465, 134))
    out.append(arrow(342, 154, 384, 154, AMBER))

    out.append(arrow(230, 175, 205, 198))
    out.append(arrow(460, 175, 270, 198))
    out.append(arrow(560, 109, 295, 198))
    out.append(arrow(338, 218, 380, 218, CORAL))

    out.append(arrow(496, 175, 515, 198))
    out.append(arrow(280, 175, 445, 198))

    out.append(arrow(470, 239, 235, 260, TEAL, "arrT"))
    out.append(arrow(525, 239, 505, 260, TEAL, "arrT"))

    return svg_wrap(W, H, "".join(out))


def svg_diag_cliff() -> str:
    """Schematic of the dyadic carry boundary C = P*2^k, cliff/below/after, and checkpoint recovery."""
    W, H = 680, 205
    out = [
        '<defs>'
        f'<marker id="ac" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="{CORAL}"/></marker>'
        f'<marker id="at" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="{TEAL}"/></marker>'
        '</defs>'
    ]
    # Regions
    xC = 385
    # Left block [C-2^k, C)
    out.append(f'<rect x="38" y="34" width="{xC-38}" height="128" rx="6" fill="{BG_SOFT}" stroke="{LINE}"/>')
    # Right block [C, C+2^k)
    out.append(f'<rect x="{xC}" y="34" width="258" height="128" rx="6" fill="{CREAM}" stroke="#E5D5B7"/>')
    # Priority zone [C-(k+16), C]
    out.append(f'<rect x="215" y="34" width="{xC-215}" height="128" fill="{AMBER_LIGHT}" opacity="0.55"/>')
    # Boundary C
    out.append(f'<line x1="{xC}" y1="24" x2="{xC}" y2="168" stroke="{INDIGO}" stroke-width="2" stroke-dasharray="5,3"/>')
    out.append(f'<text x="{xC}" y="19" text-anchor="middle" font-size="10" font-weight="700" fill="{INDIGO}">경계 C = P · 2ᵏ</text>')
    # Diagonal v = i (schematic tilted line)
    out.append(f'<line x1="60" y1="152" x2="610" y2="54" stroke="{TEAL}" stroke-width="1.8" stroke-dasharray="6,4"/>')
    out.append(f'<text x="108" y="131" font-size="8.6" font-weight="700" fill="{TEAL}" transform="rotate(-10 108 131)">대각선 v = i</text>')

    # Trajectory: start above diagonal at i=C-u, drop below C (cliff), bounce under C (below), recover by C+5 (after)
    pts = [
        (242, 76),   # i = C-u, v = C+z
        (272, 128),  # cliff drop: v < C
        (308, 140),  # below
        (346, 134),  # below
        (385, 118),  # at C: r_C <= R_*
        (430, 96),   # C+1
        (478, 72),   # C+2 or C+5: above diagonal!
    ]
    d = f"M {pts[0][0]} {pts[0][1]}"
    for p in pts[1:]:
        d += f" L {p[0]} {p[1]}"
    out.append(f'<path d="{d}" fill="none" stroke="{CORAL}" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round" marker-end="url(#ac)"/>')

    # Vertical labels for equations
    out.append(f'<circle cx="{pts[0][0]}" cy="{pts[0][1]}" r="4.5" fill="{INDIGO}"/>')
    out.append(f'<rect x="{pts[0][0]-38}" y="{pts[0][1]-20}" width="76" height="13" rx="3.5" fill="#FFF" fill-opacity="0.95"/>')
    out.append(f'<text x="{pts[0][0]}" y="{pts[0][1]-10.5}" text-anchor="middle" font-size="8.0" font-weight="700" fill="{INDIGO}">i=C−u, v=C+z</text>')
    out.append(f'<text x="234" y="108" font-size="8" font-weight="700" fill="{ROSE}">cliff</text>')
    out.append(f'<text x="328" y="154" text-anchor="middle" font-size="8" font-weight="700" fill="{AMBER}">below (r≤M&lt;4k)</text>')
    out.append(f'<circle cx="{pts[4][0]}" cy="{pts[4][1]}" r="4" fill="{AMBER}"/>')
    out.append(f'<rect x="{pts[4][0]+6}" y="{pts[4][1]+3}" width="46" height="13" rx="3" fill="#FFF" fill-opacity="0.9"/>')
    out.append(f'<text x="{pts[4][0]+9}" y="{pts[4][1]+13}" font-size="8" font-weight="700" fill="{AMBER}">r<tspan dy="1.8" font-size="6.1">C</tspan><tspan dy="-1.8"> ≤ R*</tspan></text>')
    out.append(f'<circle cx="{pts[6][0]}" cy="{pts[6][1]}" r="5" fill="{TEAL}"/>')
    out.append(f'<rect x="{pts[6][0]+10}" y="{pts[6][1]-10}" width="114" height="30" rx="5" fill="#F0FDFA" fill-opacity="0.95" stroke="{TEAL}" stroke-width="0.7"/>')
    out.append(f'<text x="{pts[6][0]+16}" y="{pts[6][1]+3}" font-size="8.4" font-weight="700" fill="{TEAL}">체크포인트 복귀!</text>')
    out.append(f'<text x="{pts[6][0]+16}" y="{pts[6][1]+15}" font-size="7.8" fill="{MUTED}">C, C+1, C+2, C+5 중 하나</text>')

    # Zone labels
    out.append(f'<text x="125" y="49" text-anchor="middle" font-size="8.7" font-weight="700" fill="{SLATE}">u &gt; k+16: 즉시 체크포인트</text>')
    out.append(f'<text x="300" y="47" text-anchor="middle" font-size="8.5" font-weight="700" fill="{AMBER}">우선 구간 (u ≤ k+16)</text>')
    out.append(f'<text x="520" y="49" text-anchor="middle" font-size="8.7" font-weight="700" fill="{INDIGO}">i = C + j  (식 after)</text>')

    # Exit boxes summary strip at bottom
    exits = [
        (408, "r_C ≤ 0 → C"),
        (488, "r_{C+1} < 0 → C+1"),
        (568, "r_{C+1} > 0 → C+2"),
    ]
    out.append(f'<text x="340" y="182" text-anchor="middle" font-size="8.8" fill="{INK}"><tspan font-weight="700">r<tspan dy="2" font-size="6.5">C</tspan><tspan dy="-2"> 이후 5걸음 이내 회복:</tspan></tspan>  r<tspan dy="2" font-size="6.5">C</tspan><tspan dy="-2">≤0 ⇒ C  |  r</tspan><tspan dy="2" font-size="6.5">C+1</tspan><tspan dy="-2">&lt;0 ⇒ C+1  |  r</tspan><tspan dy="2" font-size="6.5">C+1</tspan><tspan dy="-2">&gt;0 ⇒ C+2 (r≤−3)  |  r</tspan><tspan dy="2" font-size="6.5">C+1</tspan><tspan dy="-2">=0 ⇒ 0, 0, 1, 2−k ⇒ C+5</tspan></text>')
    out.append(f'<text x="340" y="196" text-anchor="middle" font-size="8.3" fill="{MUTED}">두 블록 [C−2ᵏ, C+2ᵏ) 밖으로 나가지 않으며, k≥32에서 B−C ≥ 2³² &gt; 5 이므로 항상 C+5 &lt; B</text>')
    return svg_wrap(W, H, "".join(out))


def svg_exception_tree() -> str:
    """Backward predecessor table for the lone small-carry exception (k,u,z)=(6,1,0)."""
    W, H = 680, 195
    cols = [
        (64, ["∅"], "56", ROSE),
        (134, ["69"], "57", AMBER),
        (206, ["69"], "58", AMBER),
        (278, ["69"], "59", AMBER),
        (352, ["67","68"], "60", INDIGO),
        (430, ["67","68"], "61", INDIGO),
        (504, ["66"], "62", INDIGO),
        (572, ["64"], "63", TEAL),
        (634, ["60"], "64", ROSE),
    ]
    out = [
        f'<rect x="24" y="20" width="632" height="122" rx="10" fill="{BG_SOFT}" stroke="{LINE}"/>',
        f'<text x="340" y="14" text-anchor="middle" font-size="9.5" font-weight="700" fill="{INK}">유일한 예외 (k=6, u=1, z=0) → D = C−64 기준 역상 8단계 (t = 64 → 56)</text>',
    ]
    # Diagonal band reference line v = t + 16
    out.append(f'<text x="134" y="38" text-anchor="middle" font-size="8" font-weight="700" fill="{SAGE}">a=57에서 여유 16 → v≥73</text>')
    out.append(f'<line x1="100" y1="45" x2="620" y2="45" stroke="{SAGE}" stroke-width="1.5" stroke-dasharray="4,3"/>')
    out.append(f'<text x="580" y="39" text-anchor="middle" font-size="7.6" fill="{SAGE}">v = t + 16 (역상 최대 69보다 항상 위!)</text>')

    # Draw arrows between consecutive columns
    for i in range(len(cols) - 1, 0, -1):
        x2, vals2, _, _ = cols[i]
        x1, vals1, _, col1 = cols[i - 1]
        y2 = 90
        y1 = 90
        out.append(f'<line x1="{x2-20}" y1="{y2}" x2="{x1+20}" y2="{y1}" stroke="#64748B" stroke-width="1.5"/>')
        # small left triangle
        out.append(f'<polygon points="{x1+20},{y1} {x1+26},{y1-3.5} {x1+26},{y1+3.5}" fill="#64748B"/>')

    # Draw nodes
    for x, vals, tstr, col in cols:
        fill = "#FFF" if vals != ["∅"] else ROSE_LIGHT
        text_s = ", ".join(vals)
        w = 48 if len(vals) == 2 else 36
        out.append(f'<rect x="{x-w/2:.1f}" y="72" width="{w}" height="34" rx="8" fill="{fill}" stroke="{col}" stroke-width="2"/>')
        out.append(f'<text x="{x:.1f}" y="93" text-anchor="middle" font-size="11" font-weight="700" fill="{col}">{text_s}</text>')
        out.append(f'<text x="{x:.1f}" y="124" text-anchor="middle" font-size="8.6" font-weight="700" fill="{MUTED}">t={tstr}</text>')

    # Margin 12 vs 13 callout
    out.append(f'<rect x="24" y="150" width="632" height="36" rx="8" fill="{CREAM}" stroke="#E5D5B7"/>')
    out.append(f'<text x="340" y="165" text-anchor="middle" font-size="8.9" fill="{INK}"><tspan font-weight="700" fill="{TEAL}">최소 여유 = 13:</tspan>  a=57에서 역상 최대가 69 (=57+12)이므로, 여유 13이면 v_a ≥ 70으로 역상 탈락!</text>')
    out.append(f'<text x="340" y="179" text-anchor="middle" font-size="8.2" fill="{ROSE}">여유 12 반례:  a = 57, v₅₇ = 69  →  v₆₄ = 60  →  v₉₉₄ = −3  (원고의 여유 16은 3칸 더 넉넉)</text>')
    return svg_wrap(W, H, "".join(out))


def svg_margin12_failure() -> str:
    """Real Python-computed plot of the exact counterexample a=57, v=69 -> v_994=-3."""
    vs = []
    v = 69
    for i in range(57, 995):
        vs.append((i, v))
        v = v + s2(v) + 1 - s2(i) if v >= 0 else v

    # Note: vs contains i=57..994
    W, H = 680, 175
    ml, mr, mt, mb = 44, 24, 22, 30
    imin, imax = 57, 994
    vmin, vmax = -20, 1020

    def sx(i: float) -> float:
        return ml + (i - imin) / (imax - imin) * (W - ml - mr)
    def sy(y: float) -> float:
        return H - mb - (y - vmin) / (vmax - vmin) * (H - mt - mb)

    out = []
    for gy in [0, 250, 500, 750, 1000]:
        y = sy(gy)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-mr}" y2="{y:.1f}" stroke="#E6ECF3" stroke-width="1"/>')
        out.append(f'<text x="{ml-6}" y="{y+3:.1f}" text-anchor="end" font-size="8.5" fill="{MUTED}">{gy}</text>')
    # Zero line
    out.append(f'<line x1="{ml}" y1="{sy(0):.1f}" x2="{W-mr}" y2="{sy(0):.1f}" stroke="{ROSE}" stroke-width="1.1" stroke-dasharray="4,3"/>')
    # Diagonal v = i
    out.append(f'<line x1="{sx(57):.1f}" y1="{sy(57):.1f}" x2="{sx(994):.1f}" y2="{sy(994):.1f}" stroke="{TEAL}" stroke-width="1.2" stroke-dasharray="5,4" opacity="0.7"/>')
    out.append(f'<text x="{sx(720):.1f}" y="{sy(765):.1f}" font-size="8" font-weight="700" fill="{TEAL}" transform="rotate(-17 {sx(720):.1f} {sy(765):.1f})">대각선 v = i</text>')

    # Subsample slightly while keeping extrema & endpoints
    pts = " ".join(f"{sx(i):.1f},{sy(y):.1f}" for i, y in vs[::2] + [vs[-1]])
    out.append(f'<polyline points="{pts}" fill="none" stroke="{CORAL}" stroke-width="1.8"/>')

    # Key markers: (57,69), (64,60), (994,-3)
    for (i, y, col, lab, dx, dy) in [
        (57, 69, INDIGO, "(57, 69)", 24, -18),
        (64, 60, AMBER, "i=64: v=60!", 36, 17),
        (994, -3, ROSE, "i=994: v=−3", -42, -16),
    ]:
        px, py = sx(i), sy(y)
        out.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="4.2" fill="{col}" stroke="#fff" stroke-width="1.2"/>')
        out.append(f'<rect x="{px+dx-30:.1f}" y="{py+dy-9.5:.1f}" width="60" height="13" rx="3.5" fill="#FFF" fill-opacity="0.93"/>')
        out.append(f'<text x="{px+dx:.1f}" y="{py+dy:.1f}" text-anchor="middle" font-size="8.1" font-weight="700" fill="{col}">{lab}</text>')

    for gx in [57, 250, 500, 750, 994]:
        out.append(f'<text x="{sx(gx):.1f}" y="{H-mb+14}" text-anchor="middle" font-size="8.5" fill="{MUTED}">{gx}</text>')
    out.append(f'<text x="{W/2:.1f}" y="13" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">실제 계산: a=57, v=69 (여유 12) 궤적이 994에서 음수로 붕괴하는 장면</text>')
    return svg_wrap(W, H, "".join(out))


def svg_forward_exps() -> str:
    """Bar chart of tabulated forward return exponents j for p = 2..15."""
    data = [(2,5),(3,6),(4,7),(5,9),(6,10),(7,11),(8,12),(9,14),(10,15),(11,16),(12,17),(13,18),(14,19),(15,21)]
    W, H = 680, 155
    ml, mr, mt, mb = 44, 24, 22, 30
    bw = (W - ml - mr) / len(data)
    ymax = 24
    out = [f'<text x="{W/2:.1f}" y="14" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">보조정리 3 (forward): p = 2…15의 첫 바닥 복귀 지수 j  (Z<tspan dy="2" font-size="6.6">2ʲ</tspan><tspan dy="-2"> = 2ᵖ)</tspan></text>']
    for gy in [0, 5, 10, 15, 20]:
        y = H - mb - gy / ymax * (H - mt - mb)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-mr}" y2="{y:.1f}" stroke="#E6ECF3" stroke-width="1"/>')
        out.append(f'<text x="{ml-6}" y="{y+3:.1f}" text-anchor="end" font-size="8.5" fill="{MUTED}">{gy}</text>')
    for idx, (p, j) in enumerate(data):
        x = ml + idx * bw + 6
        w = bw - 12
        bh = j / ymax * (H - mt - mb)
        y = H - mb - bh
        col = CORAL if p == 5 else (INDIGO_MID if p <= 14 else TEAL)
        out.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{bh:.1f}" rx="4" fill="{col}" opacity="0.88"/>')
        out.append(f'<text x="{x+w/2:.1f}" y="{y-4:.1f}" text-anchor="middle" font-size="8.2" font-weight="700" fill="{col}">{j}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="{H-mb+13}" text-anchor="middle" font-size="8.3" fill="{MUTED}">p={p}</text>')
    # Highlight p=5 used in Lemma 5
    out.append(f'<text x="{ml+3.5*bw:.1f}" y="{mt+11}" text-anchor="middle" font-size="7.6" font-weight="700" fill="{CORAL}">보조정리 5 (18≤k≤30) 사용</text>')
    return svg_wrap(W, H, "".join(out))


def svg_rev_ratio() -> str:
    """Real plot of Lemma 2 exponent ratio p*(7/4)^(p+2) / 2^(p-3) for p=64..88."""
    ps = list(range(64, 89))
    rs = [p * (7 / 4) ** (p + 2) / (2 ** (p - 3)) for p in ps]
    W, H = 680, 155
    ml, mr, mt, mb = 48, 24, 24, 30
    ymax = 0.42

    def sx(p: int) -> float:
        return ml + (p - ps[0]) / (ps[-1] - ps[0]) * (W - ml - mr)
    def sy(r: float) -> float:
        return H - mb - r / ymax * (H - mt - mb)

    out = [f'<text x="{W/2:.1f}" y="14" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">보조정리 2 비율 점검: p·(7/4)ᵖ⁺² / 2ᵖ⁻³  (요구 조건 &lt; 1, p=64에서 0.305)</text>']
    for gy in [0.0, 0.1, 0.2, 0.3, 0.4]:
        y = sy(gy)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-mr}" y2="{y:.1f}" stroke="#E6ECF3" stroke-width="1"/>')
        out.append(f'<text x="{ml-6}" y="{y+3:.1f}" text-anchor="end" font-size="8.4" fill="{MUTED}">{gy:.1f}</text>')
    # Area fill
    area = f"M {sx(ps[0]):.1f} {sy(0):.1f} " + " ".join(f"L {sx(p):.1f} {sy(r):.1f}" for p, r in zip(ps, rs)) + f" L {sx(ps[-1]):.1f} {sy(0):.1f} Z"
    out.append(f'<path d="{area}" fill="{INDIGO_LIGHT}" opacity="0.7"/>')
    line = " ".join(f"{sx(p):.1f},{sy(r):.1f}" for p, r in zip(ps, rs))
    out.append(f'<polyline points="{line}" fill="none" stroke="{INDIGO}" stroke-width="2.4"/>')
    out.append(f'<circle cx="{sx(64):.1f}" cy="{sy(rs[0]):.1f}" r="4.5" fill="{ROSE}"/>')
    out.append(f'<text x="{sx(64)+54:.1f}" y="{sy(rs[0])-4:.1f}" font-size="8.5" font-weight="700" fill="{ROSE}">p=64: {rs[0]:.3f} (감소!)</text>')
    out.append(f'<text x="{W-mr-8}" y="{sy(0.36):.1f}" text-anchor="end" font-size="8" fill="{TEAL}" font-weight="700">H/4 &gt; 2ᵖ⁻³ 기준 (2ᵖ⁻¹ 대비 0.0762 &lt; 0.25)</text>')
    for p in range(64, 89, 4):
        out.append(f'<text x="{sx(p):.1f}" y="{H-mb+14}" text-anchor="middle" font-size="8.4" fill="{MUTED}">{p}</text>')
    return svg_wrap(W, H, "".join(out))


def svg_carry_slack() -> str:
    """Real Python-computed slack 2k - R* - 2*bits(M) - 4 for k=32..160."""
    G = G_table(4 * 165)
    pts = []
    for k in range(32, 161):
        R = M = 0
        for j in range(k + 15, -1, -1):
            R = max(k - 2, G[max(0, R - 1)]) - s2(j)
            M = max(M, R)
        slack = 2 * k - R - 2 * M.bit_length() - 4
        pts.append((k, slack))

    W, H = 680, 155
    ml, mr, mt, mb = 44, 24, 24, 30
    kmin, kmax = 32, 160
    smax = max(s for _, s in pts) + 20

    def sx(k: int) -> float:
        return ml + (k - kmin) / (kmax - kmin) * (W - ml - mr)
    def sy(s: float) -> float:
        return H - mb - s / smax * (H - mt - mb)

    out = [f'<text x="{W/2:.1f}" y="14" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">실제 계산: 큰 올림 둘째 부등식 여유 2k − R* − 2·bits(M) − 4  (k = 32…160)</text>']
    for gy in [0, 50, 100, 150, 200]:
        if gy > smax: continue
        y = sy(gy)
        out.append(f'<line x1="{ml}" y1="{y:.1f}" x2="{W-mr}" y2="{y:.1f}" stroke="#E6ECF3" stroke-width="1"/>')
        out.append(f'<text x="{ml-6}" y="{y+3:.1f}" text-anchor="end" font-size="8.4" fill="{MUTED}">{gy}</text>')
    poly = " ".join(f"{sx(k):.1f},{sy(s):.1f}" for k, s in pts)
    out.append(f'<polyline points="{poly}" fill="none" stroke="{TEAL}" stroke-width="1.9"/>')
    k0, s0 = pts[0]
    out.append(f'<circle cx="{sx(k0):.1f}" cy="{sy(s0):.1f}" r="4.5" fill="{ROSE}"/>')
    out.append(f'<rect x="{sx(k0)+8:.1f}" y="{sy(s0)-34:.1f}" width="92" height="14" rx="4" fill="#FFF1F2" stroke="{ROSE}" stroke-width="0.6"/>')
    out.append(f'<text x="{sx(k0)+54:.1f}" y="{sy(s0)-24:.1f}" text-anchor="middle" font-size="8.1" font-weight="700" fill="{ROSE}">최소 여유 {s0} (k={k0})</text>')
    out.append(f'<line x1="{sx(k0)+2:.1f}" y1="{sy(s0)-3:.1f}" x2="{sx(k0)+18:.1f}" y2="{sy(s0)-20:.1f}" stroke="{ROSE}" stroke-width="1"/>')
    for gx in [32, 64, 96, 128, 160]:
        out.append(f'<text x="{sx(gx):.1f}" y="{H-mb+14}" text-anchor="middle" font-size="8.4" fill="{MUTED}">k={gx}</text>')
    return svg_wrap(W, H, "".join(out))


def svg_cap_k16() -> str:
    """Real Python-computed cap curve for k=16 (M=65536), showing z_j vs j and 3M/4 limit."""
    k = 16
    M = 1 << k
    G = G_table(2 * M)
    v = M - 1
    samples = []
    for j in range(M):
        if j % 512 == 0 or j == M - 1:
            samples.append((j, v - M))
        v = G[v] - s2(j)
        if j != M - 1:
            v = min(v, M + j)
    final_z = v - M
    samples.append((M, final_z))

    W, H = 680, 160
    ml, mr, mt, mb = 50, 26, 24, 30
    ymax = M

    def sx(j: float) -> float:
        return ml + j / M * (W - ml - mr)
    def sy(z: float) -> float:
        return H - mb - z / ymax * (H - mt - mb)

    out = [f'<text x="{W/2:.1f}" y="14" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">실제 계산: 보조정리 5 기저 k = 16 (M = 65,536) 상계 곡선 z_j  →  끝값 {final_z:,}</text>']
    # 3M/4 cap line
    ycap = sy(3 * M // 4)
    out.append(f'<rect x="{ml}" y="{mt}" width="{W-ml-mr}" height="{ycap-mt:.1f}" fill="{ROSE_LIGHT}" opacity="0.5"/>')
    out.append(f'<line x1="{ml}" y1="{ycap:.1f}" x2="{W-mr}" y2="{ycap:.1f}" stroke="{ROSE}" stroke-width="1.6" stroke-dasharray="5,3"/>')
    out.append(f'<text x="{ml+8}" y="{ycap-5:.1f}" font-size="8.3" font-weight="700" fill="{ROSE}">목표 상한 3M/4 = 49,152</text>')
    # Diagonal z = j
    out.append(f'<line x1="{sx(0):.1f}" y1="{sy(0):.1f}" x2="{sx(M):.1f}" y2="{sy(M):.1f}" stroke="#94A3B8" stroke-width="1.2" stroke-dasharray="4,4"/>')
    out.append(f'<text x="{sx(22000):.1f}" y="{sy(26000):.1f}" font-size="7.9" fill="{MUTED}" transform="rotate(-14 {sx(22000):.1f} {sy(26000):.1f})">상한 z = j (v_i &lt; i)</text>')
    # Curve
    poly = " ".join(f"{sx(j):.1f},{sy(z):.1f}" for j, z in samples)
    out.append(f'<polyline points="{poly}" fill="none" stroke="{TEAL}" stroke-width="2.1"/>')
    out.append(f'<circle cx="{sx(M):.1f}" cy="{sy(final_z):.1f}" r="4.5" fill="{TEAL}" stroke="#fff" stroke-width="1.3"/>')
    out.append(f'<text x="{sx(M)-46:.1f}" y="{sy(final_z)+15:.1f}" text-anchor="middle" font-size="8.3" font-weight="700" fill="{TEAL}">{final_z:,} (&lt; M/2!)</text>')
    for gy in [0, 16384, 32768, 49152, 65536]:
        out.append(f'<text x="{ml-6}" y="{sy(gy)+3:.1f}" text-anchor="end" font-size="7.8" fill="{MUTED}">{gy//1024}K</text>')
    for gx in [0, 16384, 32768, 49152, 65536]:
        out.append(f'<text x="{sx(gx):.1f}" y="{H-mb+14}" text-anchor="middle" font-size="7.8" fill="{MUTED}">{gx//1024}K</text>')
    return svg_wrap(W, H, "".join(out))


def svg_descent_timeline() -> str:
    """Visual timeline of Proposition 7: time t decreasing from U=2^(K/2) to 1."""
    W, H = 680, 178
    out = [
        f'<text x="{W/2:.1f}" y="15" text-anchor="middle" font-size="9.6" font-weight="700" fill="{INK}">명제 7 타임라인: 시각 t가 U = 2^(K/2)에서 1까지 거꾸로 감소 (K = 2ᵏ, D = k−1 = K_r)</text>'
    ]
    # Blocks along timeline (left-to-right represents chronological order!)
    segs = [
        (24, 96, "초기 축소", "2^(K/8)걸음", "[-K/2, K+1.8k]", INDIGO_LIGHT, INDIGO),
        (124, 62, "…", "s(t−1)≤k+2", "≥ −k−2", BG_SOFT, MUTED),
        (190, 108, "첫 구간", "3K → 2K", "보조정리 5 → 7K/8", AMBER_LIGHT, AMBER),
        (302, 112, "둘째 구간", "2K → K", "보조정리 4 + early", CORAL_LIGHT, CORAL),
        (418, 128, "P₀(D) 정확 구간!", "K/2+2^(D/2) → K/2+1", "e 소멸! P₀(D) 적용", TEAL_LIGHT, TEAL),
        (550, 106, "마무리", "K/2 → 1", "동일 궤도 유지", SAGE_LIGHT, SAGE),
    ]
    for x, w, title, sub, foot, fill, col in segs:
        out.append(f'<rect x="{x}" y="38" width="{w}" height="68" rx="9" fill="{fill}" stroke="{col}" stroke-width="1.6"/>')
        out.append(f'<text x="{x+w/2:.1f}" y="60" text-anchor="middle" font-size="9.3" font-weight="700" fill="{col}">{title}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="76" text-anchor="middle" font-size="7.6" fill="{INK}">{sub}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="93" text-anchor="middle" font-size="7.2" fill="{MUTED}">{foot}</text>')

    # Lower highlight bracket for z = y - K (e vanishes!)
    out.append(f'<path d="M 418 116 L 418 124 L 656 124 L 656 116" fill="none" stroke="{TEAL}" stroke-width="1.8"/>')
    out.append(f'<text x="537" y="138" text-anchor="middle" font-size="8.4" font-weight="700" fill="{TEAL}">원점 이동 z = y − K  ⇒  e ∈ {{0, 1}}가 식에서 완전히 증발!</text>')

    # Key entry condition badge at t=K
    out.append(f'<line x1="416" y1="26" x2="416" y2="112" stroke="{ROSE}" stroke-width="1.6" stroke-dasharray="3,2"/>')
    out.append(f'<text x="392" y="30" text-anchor="end" font-size="7.7" font-weight="700" fill="{ROSE}">t=K: y=−1 또는 −1−H³ ≤ y−K ≤ 1.8k</text>')

    # Bottom tower strip
    out.append(f'<rect x="24" y="148" width="632" height="24" rx="6" fill="{CREAM}" stroke="#E5D5B7"/>')
    out.append(f'<text x="340" y="164" text-anchor="middle" font-size="8.5" fill="{INK}"><tspan font-weight="700">귀납 탑:</tspan>   P₀(1024) [base: {{962}}]  ⟹  P₀, P₁(2¹⁰²⁵)  ⟹  P₀, P₁(2^(2¹⁰²⁵+1))  ⟹  ⋯  ⟹  <tspan font-weight="700" fill="{TEAL}">모든 r에서 P₁(K<tspan dy="2" font-size="6.4">r+1</tspan><tspan dy="-2">)</tspan></tspan></text>')
    return svg_wrap(W, H, "".join(out))


def svg_three_blocks() -> str:
    """Schematic of the Section 5 three-block (c, c, c+1) embedding."""
    W, H = 680, 210
    out = [
        '<defs>'
        f'<marker id="a5" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="{INK}"/></marker>'
        f'<marker id="a5t" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="{TEAL}"/></marker>'
        '</defs>'
    ]
    # Header
    out.append(f'<text x="{W/2:.1f}" y="15" text-anchor="middle" font-size="9.6" font-weight="700" fill="{INK}">5절 임베딩: 세 연속 길이-A² 블록 (접두부 합 c, c, c+1)  ·  N = (4a + 1)A²</text>')

    # Three blocks
    blocks = [
        (32, 194, "1블록: [N, N+A²)", "접두 4a+1  ⇒  합 c", "보조정리 4 · 5로 정렬", BG_SOFT, INDIGO_MID, INDIGO),
        (238, 194, "2블록: [N+A², N+2A²)", "접두 4a+2  ⇒  합 c", "early + 재표기 (시계 q−1)", AMBER_LIGHT, AMBER, AMBER),
        (444, 204, "3블록: [N+2A², N+3A²)", "접두 4a+3  ⇒  합 c+1", "정확히 P₁(h) 동역학!", TEAL_LIGHT, TEAL, TEAL),
    ]
    for x, w, title, sub, note, fill, stroke, col in blocks:
        out.append(f'<rect x="{x}" y="30" width="{w}" height="114" rx="10" fill="{fill}" stroke="{stroke}" stroke-width="1.8"/>')
        out.append(f'<text x="{x+w/2:.1f}" y="48" text-anchor="middle" font-size="9.3" font-weight="700" fill="{col}">{title}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="62" text-anchor="middle" font-size="7.9" fill="{INK}">{sub}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="135" text-anchor="middle" font-size="7.7" font-weight="700" fill="{col}">{note}</text>')

    # Internal flow arrows: [1, N] -> [N, N+2c]
    out.append(f'<rect x="44" y="76" width="76" height="40" rx="6" fill="#fff" stroke="{INDIGO}" stroke-width="1.2"/>')
    out.append(f'<text x="82" y="93" text-anchor="middle" font-size="7.8" font-weight="700" fill="{INDIGO}">모든 x ∈ [1, N]</text>')
    out.append(f'<text x="82" y="106" text-anchor="middle" font-size="7.4" fill="{MUTED}">→ N + [0, 2c]</text>')

    # Split from block 1 to block 2 (small vs large)
    out.append(f'<rect x="140" y="74" width="74" height="20" rx="5" fill="#fff" stroke="{CORAL}" stroke-width="1.1"/>')
    out.append(f'<text x="177" y="87" text-anchor="middle" font-size="7.2" fill="{CORAL}">작은: ≤ h+1.8k</text>')
    out.append(f'<rect x="140" y="100" width="74" height="20" rx="5" fill="#fff" stroke="{INDIGO}" stroke-width="1.1"/>')
    out.append(f'<text x="177" y="113" text-anchor="middle" font-size="7.2" fill="{INDIGO}">큰: ≥ A/8−1</text>')
    out.append(f'<line x1="120" y1="88" x2="140" y2="84" stroke="{INK}" stroke-width="1.2" marker-end="url(#a5)"/>')
    out.append(f'<line x1="120" y1="104" x2="140" y2="110" stroke="{INK}" stroke-width="1.2" marker-end="url(#a5)"/>')

    # Inside block 2 -> narrow band at N+2A^2
    out.append(f'<rect x="252" y="74" width="110" height="46" rx="6" fill="#fff" stroke="{AMBER}" stroke-width="1.2"/>')
    out.append(f'<text x="307" y="90" text-anchor="middle" font-size="7.6" font-weight="700" fill="{AMBER}">작은: 행3 안에 음수</text>')
    out.append(f'<text x="307" y="102" text-anchor="middle" font-size="7.3" fill="{MUTED}">큰: 늦게 음수 (i≥J)</text>')
    out.append(f'<text x="307" y="114" text-anchor="middle" font-size="7.1" fill="{ROSE}">재표기 ≤ 1회!</text>')
    out.append(f'<line x1="214" y1="84" x2="252" y2="88" stroke="{INK}" stroke-width="1.2" marker-end="url(#a5)"/>')
    out.append(f'<line x1="214" y1="110" x2="252" y2="104" stroke="{INK}" stroke-width="1.2" marker-end="url(#a5)"/>')

    # Vertical BAND bar between block 2 and 3!
    out.append(f'<rect x="380" y="68" width="56" height="58" rx="6" fill="{ROSE_LIGHT}" stroke="{ROSE}" stroke-width="1.8"/>')
    out.append(f'<text x="408" y="85" text-anchor="middle" font-size="8" font-weight="700" fill="{ROSE}">띠 (band)</text>')
    out.append(f'<text x="408" y="98" text-anchor="middle" font-size="6.9" fill="{INK}">−h−1 ≤ y₀</text>')
    out.append(f'<text x="408" y="109" text-anchor="middle" font-size="6.9" fill="{INK}">≤ h+1.8k</text>')
    out.append(f'<line x1="362" y1="97" x2="380" y2="97" stroke="{INK}" stroke-width="1.3" marker-end="url(#a5)"/>')

    # Inside block 3 -> common point!
    out.append(f'<rect x="456" y="74" width="90" height="46" rx="6" fill="#fff" stroke="{TEAL}" stroke-width="1.2"/>')
    out.append(f'<text x="501" y="90" text-anchor="middle" font-size="7.5" font-weight="700" fill="{TEAL}">j=0: −2h≤y₁≤h</text>')
    out.append(f'<text x="501" y="103" text-anchor="middle" font-size="7.2" fill="{INK}">1≤j&lt;A: t=A−j</text>')
    out.append(f'<text x="501" y="114" text-anchor="middle" font-size="7" fill="{MUTED}">−A &lt; y_j &lt; A</text>')
    out.append(f'<line x1="436" y1="97" x2="456" y2="97" stroke="{TEAL}" stroke-width="1.5" marker-end="url(#a5t)"/>')

    # Common point circle
    out.append(f'<circle cx="596" cy="97" r="24" fill="{TEAL}"/>')
    out.append(f'<text x="596" y="94" text-anchor="middle" font-size="8.4" font-weight="700" fill="#fff">공통점!</text>')
    out.append(f'<text x="596" y="106" text-anchor="middle" font-size="6.6" fill="{TEAL_LIGHT}">N+3A²+y_A</text>')
    out.append(f'<line x1="546" y1="97" x2="572" y2="97" stroke="{TEAL}" stroke-width="1.8" marker-end="url(#a5t)"/>')

    # Subtle reminder at bottom
    out.append(f'<rect x="32" y="155" width="616" height="42" rx="8" fill="{CREAM}" stroke="#E5D5B7"/>')
    out.append(f'<text x="340" y="172" text-anchor="middle" font-size="8.4" fill="{INK}"><tspan font-weight="700" fill="{ROSE}">주의 2가지:</tspan>  ① 띠에서 <tspan font-weight="700">y₀ &lt; 0</tspan>이면 물리적으로 2블록 끝이므로 첫 걸음은 2블록 규칙 사용   ② <tspan font-weight="700">t = 2^(h/2)</tspan> 갱신 <tspan font-weight="700">직전</tspan>부터 P₁(h) 적용</text>')
    out.append(f'<text x="340" y="187" text-anchor="middle" font-size="8.1" fill="{MUTED}">각 궤도가 띠를 지나는 반복 횟수는 서로 달라도, 셋째 블록 끝 물리점 N + 3A² + y_A는 완전히 동일하다.</text>')
    return svg_wrap(W, H, "".join(out))


def svg_prop8_ruler() -> str:
    """Binary bit-position ruler for Proposition 8 (N' inside [Y, Y+2^L))."""
    W, H = 680, 182
    out = [f'<text x="{W/2:.1f}" y="16" text-anchor="middle" font-size="9.5" font-weight="700" fill="{INK}">명제 8 이진 자릿수 배치도:  비트가 겹치지 않게 X 바로 뒤에 세 블록을 심는다!</text>']

    # Horizontal bit slots (MSB left -> LSB right)
    slots = [
        (28, 128, "P (p비트)", "Y = P·2^L ≥ X", "d = b + s(P)", INDIGO_LIGHT, INDIGO),
        (162, 58, "0…0", "L−E−1", "버퍼", BG_SOFT, MUTED),
        (226, 48, "1", "비트 E", "2A+3", AMBER_LIGHT, AMBER),
        (280, 56, "0…0", "E−D−1", "버퍼", BG_SOFT, MUTED),
        (342, 48, "1", "비트 D", "A+2h", CORAL_LIGHT, CORAL),
        (396, 42, "0…0", "간격", "버퍼", BG_SOFT, MUTED),
        (444, 108, "1…1 0 1", "4(2^w−1)+1", "합 w+1", TEAL_LIGHT, TEAL),
        (558, 94, "0…0 (2h비트)", "A² = 2^(2h)", "블록 내부", SAGE_LIGHT, SAGE),
    ]
    for x, w, top, mid, bot, fill, col in slots:
        out.append(f'<rect x="{x}" y="38" width="{w}" height="52" rx="6" fill="{fill}" stroke="{col}" stroke-width="1.5"/>')
        out.append(f'<text x="{x+w/2:.1f}" y="56" text-anchor="middle" font-size="8.2" font-weight="700" fill="{col}">{top}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="70" text-anchor="middle" font-size="7.2" fill="{INK}">{mid}</text>')
        out.append(f'<text x="{x+w/2:.1f}" y="82" text-anchor="middle" font-size="6.9" fill="{MUTED}">{bot}</text>')

    # Brace under bit positions E, D, ..., 2h showing strictly inside 2^L
    out.append(f'<path d="M 162 100 L 162 109 L 652 109 L 652 100" fill="none" stroke="{TEAL}" stroke-width="1.7"/>')
    out.append(f'<text x="407" y="123" text-anchor="middle" font-size="8.5" font-weight="700" fill="{TEAL}">전체가 [Y, Y + 2^L) 내부!   (N′ + 4A² &lt; Y + 2^L  ⇒  J_X − X &lt; 2^(L+1))</text>')

    # Overshoot cascade strip
    steps = [
        (32, "Y 경계", "초과 ≤ M+b < 2^E"),
        (190, "Y+2^E", "초과 ≤ d+E < 2^D"),
        (348, "Y+2^E+2^D", "초과 ≤ d+1+D < A²"),
        (506, "N′ 진입", "초과 ≤ c+2h+1 ≤ 2c"),
    ]
    for i, (x, t, s) in enumerate(steps):
        out.append(f'<rect x="{x}" y="138" width="142" height="32" rx="6" fill="#fff" stroke="#CBD5E1" stroke-width="1.2"/>')
        out.append(f'<text x="{x+71}" y="152" text-anchor="middle" font-size="8" font-weight="700" fill="{INK}">{t}</text>')
        out.append(f'<text x="{x+71}" y="164" text-anchor="middle" font-size="7.3" fill="{TEAL}">{s}</text>')
        if i < 3:
            out.append(f'<text x="{x+150}" y="158" text-anchor="middle" font-size="11" font-weight="700" fill="{MUTED}">→</text>')
    return svg_wrap(W, H, "".join(out))


def svg_borrow_no00() -> str:
    """Visual showing why no '00' in binary expansion guarantees s(q-1) <= s(q)."""
    W, H = 680, 126
    out = [f'<text x="{W/2:.1f}" y="16" text-anchor="middle" font-size="9.3" font-weight="700" fill="{INK}">보조정리 5 핵심 트릭: ‘00’이 없는 홀수 n에서 q−1을 빼도 자릿수 합이 절대 안 늘어난다!</text>']
    cases = [
        (46, "경우 1: q가 …1 로 끝남", "q    =  ⋯ 1", "q−1 =  ⋯ 0", "s(q−1) = s(q) − 1  ≤ s(q)", TEAL_LIGHT, TEAL),
        (356, "경우 2: q가 …10 으로 끝남 (…00 불가!)", "q    =  ⋯ 1 0", "q−1 =  ⋯ 0 1", "s(q−1) = s(q) − 1 + 1 = s(q)", INDIGO_LIGHT, INDIGO),
    ]
    for x, title, l1, l2, res, fill, col in cases:
        out.append(f'<rect x="{x}" y="28" width="278" height="84" rx="10" fill="{fill}" stroke="{col}" stroke-width="1.6"/>')
        out.append(f'<text x="{x+139}" y="46" text-anchor="middle" font-size="8.6" font-weight="700" fill="{col}">{title}</text>')
        out.append(f'<text x="{x+139}" y="66" text-anchor="middle" font-family="Consolas, monospace" font-size="10.2" fill="{INK}">{l1}</text>')
        out.append(f'<text x="{x+139}" y="82" text-anchor="middle" font-family="Consolas, monospace" font-size="10.2" fill="{INK}">{l2}</text>')
        out.append(f'<text x="{x+139}" y="101" text-anchor="middle" font-size="8.7" font-weight="700" fill="{col}">{res}</text>')
    return svg_wrap(W, H, "".join(out))


def svg_rev_table_doubling() -> str:
    """Diagram of Lemma 2 finite table doubling D_j^(n+1) = D_j^(n) o D_{min(j+1,m)}^(n) with absorbing N+1."""
    W, H = 680, 128
    out = [
        '<defs>'
        f'<marker id="ar" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">'
        f'<path d="M 0 1 L 10 5 L 0 9 z" fill="{INDIGO}"/></marker>'
        '</defs>',
        f'<text x="{W/2:.1f}" y="16" text-anchor="middle" font-size="9.2" font-weight="700" fill="{INK}">보조정리 2 유한 표 배증 구조:  흡수 상태 N+1이 중간 넘침까지 한 번에 검출한다</text>',
    ]
    # Left half & right half of depth n+1 word
    out.append(f'<rect x="34" y="34" width="166" height="48" rx="8" fill="{INDIGO_LIGHT}" stroke="{INDIGO_MID}" stroke-width="1.5"/>')
    out.append(f'<text x="117" y="54" text-anchor="middle" font-size="9" font-weight="700" fill="{INDIGO}">앞 절반 (최상위 비트=1)</text>')
    out.append(f'<text x="117" y="69" text-anchor="middle" font-size="8" fill="{INK}">계수 b−(j+1) → D<tspan dy="2" font-size="6.2">min(j+1,m)</tspan><tspan dy="-2">⁽ⁿ⁾</tspan></text>')

    out.append(f'<rect x="228" y="34" width="166" height="48" rx="8" fill="{TEAL_LIGHT}" stroke="{TEAL}" stroke-width="1.5"/>')
    out.append(f'<text x="311" y="54" text-anchor="middle" font-size="9" font-weight="700" fill="{TEAL}">뒤 절반 (최상위 비트=0)</text>')
    out.append(f'<text x="311" y="69" text-anchor="middle" font-size="8" fill="{INK}">계수 b−j → D_j⁽ⁿ⁾</text>')

    out.append(f'<line x1="200" y1="58" x2="228" y2="58" stroke="{INDIGO}" stroke-width="1.8" marker-end="url(#ar)"/>')

    # Absorbing state box
    out.append(f'<rect x="434" y="34" width="212" height="48" rx="8" fill="{ROSE_LIGHT}" stroke="{ROSE}" stroke-width="1.6"/>')
    out.append(f'<text x="540" y="53" text-anchor="middle" font-size="8.9" font-weight="700" fill="{ROSE}">흡수 넘침 상태 N + 1</text>')
    out.append(f'<text x="540" y="68" text-anchor="middle" font-size="7.7" fill="{INK}">도중 1회라도 초과 → 끝값도 N+1!</text>')
    out.append(f'<line x1="394" y1="58" x2="434" y2="58" stroke="{ROSE}" stroke-width="1.4" stroke-dasharray="4,3"/>')

    out.append(f'<rect x="34" y="92" width="612" height="26" rx="6" fill="{BG_SOFT}" stroke="{LINE}"/>')
    out.append(f'<text x="340" y="109" text-anchor="middle" font-size="8.4" fill="{INK}">깊이 d에서 <tspan font-weight="700" fill="{INDIGO}">모든 입력에 대해 D⁽ᵈ⁺¹⁾ = D⁽ᵈ⁾</tspan> 이고 깊이 0…d에서 <tspan font-weight="700" fill="{TEAL}">D<tspan dy="2" font-size="6.4">j</tspan><tspan dy="-2">(H) ≤ N</tspan></tspan>  ⇒  모든 깊이·모든 중간값 ≤ N!</text>')
    return svg_wrap(W, H, "".join(out))


# ---------------------------------------------------------------------------
# Shared CSS for both PDFs
# ---------------------------------------------------------------------------
COMMON_CSS = f"""
@page {{
  size: A4 portrait;
  margin: 12mm 13mm 12mm 13mm;
  @top-left {{
    content: var(--running-title);
    font-family: 'Noto Sans KR', 'Malgun Gothic', sans-serif;
    font-size: 7.5pt;
    color: #7C8798;
    letter-spacing: 0.02em;
  }}
  @top-right {{
    content: "OEIS A096303  ·  2026-12-19";
    font-family: 'Noto Sans KR', 'Malgun Gothic', sans-serif;
    font-size: 7.5pt;
    color: #7C8798;
  }}
  @bottom-center {{
    content: counter(page) " / " counter(pages);
    font-family: 'Noto Sans KR', 'Malgun Gothic', sans-serif;
    font-size: 8pt;
    color: #64748B;
  }}
}}
@page :first {{
  margin-top: 12mm;
  @top-left {{ content: none; }}
  @top-right {{ content: none; }}
}}
* {{ box-sizing: border-box; }}
body {{
  font-family: 'Noto Sans KR', 'Malgun Gothic', sans-serif;
  font-size: 9.2pt;
  line-height: 1.58;
  color: {INK};
  margin: 0;
  padding: 0;
  -webkit-print-color-adjust: exact;
  print-color-adjust: exact;
}}
.cover {{
  background: linear-gradient(135deg, #0F3D3E 0%, #1E3A5F 58%, #312E81 100%);
  color: #fff;
  padding: 16px 24px 15px;
  border-radius: 15px;
  margin-bottom: 10px;
  position: relative;
  overflow: hidden;
}}
.cover .eyebrow {{
  display: inline-block;
  font-size: 7.6pt;
  font-weight: 700;
  letter-spacing: 0.12em;
  text-transform: uppercase;
  background: rgba(255,255,255,0.16);
  padding: 3px 10px;
  border-radius: 99px;
  margin-bottom: 9px;
}}
.cover h1 {{
  font-family: 'Noto Serif KR', 'KoPubBatang', serif;
  font-size: 20.5pt;
  line-height: 1.28;
  margin: 0 0 7px 0;
  font-weight: 700;
}}
.cover .subtitle {{
  font-size: 9.6pt;
  color: #DCE8F7;
  margin: 0;
  line-height: 1.48;
}}
.cover .meta-row {{
  display: flex;
  gap: 10px;
  flex-wrap: wrap;
  margin-top: 12px;
  font-size: 7.8pt;
  color: #E2E8F0;
}}
.cover .pill {{
  background: rgba(255,255,255,0.14);
  border: 1px solid rgba(255,255,255,0.22);
  padding: 2.5px 9px;
  border-radius: 99px;
}}

h2 {{
  font-family: 'Noto Sans KR', sans-serif;
  font-size: 12.2pt;
  font-weight: 700;
  color: #0F3D3E;
  margin: 16px 0 7px 0;
  padding: 0 0 4px 0;
  border-bottom: 2px solid {TEAL_LIGHT};
  display: flex;
  align-items: center;
  gap: 7px;
  break-after: avoid;
}}
h2 .num {{
  display: inline-flex;
  align-items: center;
  justify-content: center;
  min-width: 22px;
  height: 22px;
  padding: 0 6px;
  border-radius: 6px;
  background: {TEAL};
  color: #fff;
  font-size: 8.5pt;
  font-weight: 700;
}}
h3 {{
  font-size: 10.1pt;
  font-weight: 700;
  color: {INDIGO};
  margin: 11px 0 5px 0;
  break-after: avoid;
}}
h4 {{
  font-size: 9.3pt;
  font-weight: 700;
  color: {INK};
  margin: 8px 0 3px 0;
  break-after: avoid;
}}
p {{ margin: 4px 0 6px 0; }}
ul, ol {{ margin: 3px 0 7px 0; padding-left: 18px; }}
li {{ margin-bottom: 2.6px; }}

/* Math typography */
.m {{
  font-family: 'Cambria Math', 'Georgia', serif;
  font-size: 9.6pt;
  letter-spacing: 0.01em;
}}
.eq {{
  background: {BG_SOFT};
  border-left: 3.5px solid {INDIGO_MID};
  border-radius: 0 8px 8px 0;
  padding: 7px 12px;
  margin: 7px 0 8px 0;
  font-family: 'Cambria Math', 'Georgia', serif;
  font-size: 9.9pt;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 10px;
  break-inside: avoid;
}}
.eq .eq-body {{ flex: 1; text-align: center; line-height: 1.55; }}
.eq .tag {{
  font-family: 'Noto Sans KR', sans-serif;
  font-size: 7.7pt;
  font-weight: 700;
  color: {INDIGO};
  background: {INDIGO_LIGHT};
  padding: 2px 7px;
  border-radius: 99px;
  white-space: nowrap;
}}
.hl {{
  background: linear-gradient(transparent 58%, #FEF08A 58%);
  padding: 0 2px;
  font-weight: 700;
}}
.hl-t {{
  background: linear-gradient(transparent 58%, #99F6E4 58%);
  padding: 0 2px;
  font-weight: 700;
}}
code {{
  font-family: 'Consolas', monospace;
  font-size: 8.3pt;
  background: #EEF2F7;
  color: #1E293B;
  padding: 1px 4px;
  border-radius: 4px;
}}

/* Cards & Callouts */
.hero-quote {{
  background: {CREAM};
  border: 1.5px solid #E5D5B7;
  border-left: 5px solid {AMBER};
  border-radius: 10px;
  padding: 10px 14px;
  margin: 9px 0 12px 0;
  font-size: 9.5pt;
  line-height: 1.56;
  break-inside: avoid;
}}
.callout {{
  border-radius: 9px;
  padding: 8px 12px;
  margin: 7px 0 9px 0;
  font-size: 8.7pt;
  line-height: 1.52;
  break-inside: avoid;
}}
.callout.teal {{ background: {TEAL_LIGHT}; border-left: 4px solid {TEAL}; }}
.callout.indigo {{ background: {INDIGO_LIGHT}; border-left: 4px solid {INDIGO_MID}; }}
.callout.amber {{ background: {AMBER_LIGHT}; border-left: 4px solid {AMBER}; }}
.callout.rose {{ background: {ROSE_LIGHT}; border-left: 4px solid {ROSE}; }}
.callout.sage {{ background: {SAGE_LIGHT}; border-left: 4px solid {SAGE}; }}
.callout .ctitle {{ font-weight: 700; margin-right: 4px; }}

.lemma-box {{
  border: 1.4px solid #CBD5E1;
  border-radius: 10px;
  overflow: hidden;
  margin: 9px 0 9px 0;
  break-inside: avoid;
}}
.lemma-box .lhead {{
  background: #0F3D3E;
  color: #fff;
  padding: 5px 12px;
  font-size: 9.1pt;
  font-weight: 700;
  display: flex;
  justify-content: space-between;
  align-items: center;
}}
.lemma-box.amber .lhead {{ background: {AMBER}; }}
.lemma-box.indigo .lhead {{ background: {INDIGO}; }}
.lemma-box.coral .lhead {{ background: {CORAL}; }}
.lemma-box.sage .lhead {{ background: {SAGE}; }}
.lemma-box .lbody {{ padding: 8px 12px; background: #FAFBFD; font-size: 8.9pt; }}

.proof-head {{
  display: inline-block;
  font-size: 8.1pt;
  font-weight: 700;
  color: {TEAL};
  background: {TEAL_LIGHT};
  padding: 1.5px 8px;
  border-radius: 5px;
  margin: 4px 0 3px 0;
}}
.qed {{ display: inline; float: none; margin-left: 6px; color: {TEAL}; font-weight: 700; font-size: 9.8pt; }}

.fig {{
  background: #fff;
  border: 1px solid {LINE};
  border-radius: 10px;
  padding: 6px 9px 5px;
  margin: 6px 0 8px 0;
  box-shadow: 0 1px 3px rgba(15, 23, 42, 0.04);
  break-inside: avoid;
}}
.fig .cap {{
  font-size: 7.7pt;
  color: {MUTED};
  text-align: center;
  margin-top: 3px;
}}

.grid2 {{
  display: grid;
  grid-template-columns: 1fr 1fr;
  gap: 9px;
  margin: 7px 0;
  break-inside: avoid;
}}
.grid3 {{
  display: grid;
  grid-template-columns: 1fr 1fr 1fr;
  gap: 8px;
  margin: 7px 0;
  break-inside: avoid;
}}
.card {{
  border: 1px solid {LINE};
  border-radius: 9px;
  padding: 8px 10px;
  background: #fff;
  font-size: 8.5pt;
  line-height: 1.48;
  break-inside: avoid;
}}
.card h5 {{
  margin: 0 0 4px 0;
  font-size: 8.8pt;
  display: flex;
  align-items: center;
  gap: 5px;
}}
.badge {{
  display: inline-block;
  font-size: 7pt;
  font-weight: 700;
  padding: 1px 6px;
  border-radius: 99px;
  background: {INDIGO_LIGHT};
  color: {INDIGO};
}}
.badge.rose {{ background: {ROSE_LIGHT}; color: {ROSE}; }}
.badge.teal {{ background: {TEAL_LIGHT}; color: {TEAL}; }}
.badge.amber {{ background: {AMBER_LIGHT}; color: {AMBER}; }}
.badge.sage {{ background: {SAGE_LIGHT}; color: {SAGE}; }}

table {{
  width: 100%;
  border-collapse: collapse;
  font-size: 8.1pt;
  margin: 6px 0 9px 0;
  break-inside: avoid;
}}
th {{
  background: #1E3A5F;
  color: #fff;
  font-weight: 700;
  text-align: left;
  padding: 5px 8px;
}}
td {{
  padding: 4.5px 8px;
  border-bottom: 1px solid #E2E8F0;
  vertical-align: top;
}}
tr:nth-child(even) td {{ background: #F8FAFC; }}
.pb {{ page-break-before: always; break-before: page; }}
.small {{ font-size: 8.1pt; color: {MUTED}; }}
.clearfix::after {{ content: ""; display: table; clear: both; }}
"""

# ---------------------------------------------------------------------------
# Digest 2 HTML (Intuition summary study note)
# ---------------------------------------------------------------------------
def build_digest2_html() -> str:
    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8"/>
<title>A096303 직관 요약 노트 (Digest 2)</title>
<style>
:root {{ --running-title: "A096303 직관 요약 노트 · Digest 2"; }}
{COMMON_CSS}
</style>
</head>
<body>

<div class="cover">
  <div class="eyebrow">OEIS A096303 · Digest 2 · Intuition Study Note</div>
  <h1>이진 디지털 강 합류 추측<br/>한눈에 읽는 증명 정리노트</h1>
  <p class="subtitle">
    F(x) = x + s₂(x)의 모든 양의 궤도가 왜 결국 1의 궤도와 만나는가? (정리 1)<br/>
    그리고 고정 드리프트 b에서도 왜 X + O<sub>b</sub>(X log log X / √log X) 안에서 합류하는가? (명제 8)
  </p>
  <div class="meta-row">
    <span class="pill">대상: 정리 1 · 명제 8</span>
    <span class="pill">기반: A096303_candidate.tex</span>
    <span class="pill">독립 점검: 오류/반례 없음</span>
    <span class="pill">유한 계산 7종 (매개변수 r 독립)</span>
  </div>
</div>

<div class="hero-quote">
  <strong style="color:{AMBER};">한 문장 핵심 아이디어</strong><br/>
  충분히 큰 <span class="m">h = K<sub>r</sub></span> (<span class="m">A = 2<sup>h</sup>, c = A − h − 1</span>)에서 상위 비트 합이 <span class="hl">(c, c, c + 1)</span>인 <strong>길이 A²짜리 세 연속 블록</strong>을 잡으면,
  앞 두 블록이 <span class="m">[1, N]</span>의 모든 궤도를 <strong>폭 약 2h의 좁은 띠</strong>로 압축하고,
  셋째 블록은 원점을 옮겨 적는 순간 <span class="hl-t">자릿수 길이가 log K − 1로 줄어든 더 작은 부호 점화식</span>으로 정확히 축소된다.
</div>

<div class="fig">
  {svg_river_merge()}
  <div class="cap"><b>그림 1.</b> 실제 F(x) = x + s(x) 궤도의 합류 모습. 각 출발점은 서로 다른 반복 횟수를 거쳐 중심 강(1의 궤도)의 같은 숫자에서 만난다.</div>
</div>

<h2><span class="num">1</span> 전체 증명 의존 관계도</h2>
<p class="small" style="margin:2px 0 4px 0;">아래 계층에서 유한 계산 7종은 모두 <strong>탑 변수 r과 무관한 고정 영역</strong>이다. 위에서 아래로 읽으면 정리 1과 명제 8이 동시에 따라온다.</p>
<div class="fig">
  {svg_architecture()}
  <div class="cap"><b>그림 2.</b> A096303 증명 후보의 전체 의존 관계. L0(유한 입력) → L1(비교 엔진) → L2(대각선 제어) → L3(하강·이식) → 결론.</div>
</div>

<div class="pb"></div>

<h2><span class="num">2</span> 핵심 기제 1: 대각선 점화식과 단조 비교 엔진</h2>
<p>접두부 합이 <span class="m">c = A − h − 1</span>인 구간에서 위치를 <span class="m">qA + y</span> (<span class="m">0 ≤ y &lt; A</span>)로 쓰고 보수 <span class="m">v = A − 1 − y</span>를 잡으면, 비트 반전 <span class="m">s(y) = h − s(v)</span> 덕분에 다음 핵심 식이 나온다.</p>
<div class="eq">
  <div class="eq-body">v<sub>q+1</sub> = F(v<sub>q</sub>) + 1 − s(q)</div>
  <span class="tag">대각선 식 (★)</span>
</div>
<p><strong>왜 (★)가 강력한가?</strong> ① <span class="m">v<sub>i</sub> = i</span>가 정확한 고정 해(대각선)다. ② <span class="m">v<sub>i</sub></span>가 커지면 자릿수 합 보너스가 늘고, 시계 <span class="m">s(q)</span>는 2의 거듭제곱 경계마다 급감한다. 그래서 일단 대각선 위에 올라간 궤도는 <em>아래로 못 버티고 결국 상단 B = 2<sup>m</sup>을 뚫고 탈출</em>한다.</p>

<div class="fig">
  {svg_F_vs_G()}
  <div class="cap"><b>그림 3.</b> 실제 F(x)와 누적 최댓값 G(x) = max<sub>u≤x</sub> F(u). 2의 거듭제곱 경계(8, 16)에서 F가 꺾이므로 상계 비교는 반드시 G로 수행한다.</div>
</div>

<div class="grid2">
  <div class="card" style="border-top: 3px solid {INDIGO_MID};">
    <h5><span class="badge">보조정리 2</span> 역순 비교 R<sub>b</sub>(H)</h5>
    <p><span class="m">i = 2<sup>n</sup>−1, …, 0</span> 순으로 <span class="m">Y ← max(H, G(Y)+b−s(i))</span>.<br/>
    앞 절반은 계수 <span class="m">b−1</span>, 뒤 절반은 계수 <span class="m">b</span>로 분해되며, 큰 바닥에서는 <span class="hl">R<sub>b</sub>(H) ≤ 2<sup>H/4</sup></span>까지 억눌린다. 작은 5개 바닥은 흡수 상태 <code>N+1</code> 표로 전수 확인!</p>
  </div>
  <div class="card" style="border-top: 3px solid {TEAL};">
    <h5><span class="badge teal">보조정리 3</span> 정방향 비교 H³ + 늦은 진입</h5>
    <p><span class="m">Z<sub>i+1</sub> = max(H, G(Z<sub>i</sub>)−s(i))</span> (<span class="m">H=2<sup>p</sup></span>)은 모든 <span class="m">i</span>에서 <span class="hl-t">Z<sub>i</sub> ≤ H³</span>.<br/>
    시계 최상위 비트가 <span class="m">j ≥ 6p+3</span>이면(<strong>늦은 진입</strong>) 구간 끝 <em>한 걸음 전</em>에도 바닥 H로 돌아온다.</p>
  </div>
</div>

<div class="callout sage">
  <span class="ctitle">💡 무료 재시작 원리:</span>
  바닥 <span class="m">H</span>를 둔 단조 과정은 전체 단어의 중간 시점에도 항상 <span class="m">H</span> 이상이다. 따라서 실제 궤도가 바닥 아래로 내려갔다가 다시 올라올 때마다 <strong>상계 과정을 바닥 H에서 공짜로 재시작</strong>할 수 있다!
</div>

<div class="fig">
  {svg_forward_exps()}
  <div class="cap"><b>그림 4.</b> 정방향 유한 표(<code>forward</code>). 한 번 2<sup>j</sup>에서 바닥으로 돌아오면, 뒤 절반은 항상 1을 더 빼므로 배증할 때마다 같은 상계 H³이 영구 유지된다.</div>
</div>

<div class="pb"></div>

<h2><span class="num">3</span> 핵심 기제 2: 대각선 복귀와 구간 억제 (보조정리 4 · 5)</h2>
<p><span class="m">B = 2<sup>m</sup></span> (<span class="m">m ≥ 32</span>) 위에서 (★)는 <strong>두 가지 상반된 무기</strong>를 제공한다. 대각선 위에서 출발하면 <em>위로 튀고</em>(보조정리 4), 반대로 구간 끝까지 갇혀 버리면 <em>7B/8 아래로 눌린다</em>(보조정리 5).</p>

<div class="fig">
  {svg_diag_cliff()}
  <div class="cap"><b>그림 5.</b> 큰 올림(k ≥ 32) 우선 구간의 구조. v가 경계 C 아래로 떨어져도 역순 비교(R)가 r<sub>C</sub>를 묶어, 최대 C+5 안에 다시 대각선 위로 복귀시킨다.</div>
</div>

<div class="fig">
  {svg_exception_tree()}
  <div class="cap"><b>그림 6.</b> 작은 올림(k &lt; 32) 3,041건 중 단 하나뿐인 예외 (k, u, z) = (6, 1, 0)의 역상 추적. 초기 여유 13 이상이면 이 과거는 존재할 수 없다.</div>
</div>

<div class="fig">
  {svg_margin12_failure()}
  <div class="cap"><b>그림 7.</b> 독립 검토에서 찾은 경계선 반례. 여유 12(a=57, v=69)는 실제로 i=64에서 예외값 60을 밟고 i=994에서 −3으로 떨어진다. 원고의 여유 16은 안전!</div>
</div>

<div class="grid2">
  <div class="card" style="border-top: 3px solid {AMBER};">
    <h5><span class="badge amber">보조정리 4</span> 복귀 정리</h5>
    <span class="m">a ≤ 56</span> 또는 <span class="m">v<sub>a</sub> ≥ a + 16</span>이면, 처음 <span class="m">[0, B)</span>를 벗어나는 사건은 반드시 <strong>시각 ≤ B의 상단 이탈</strong>(<span class="m">v<sub>i</sub> ≥ B</span>)이다.
  </div>
  <div class="card" style="border-top: 3px solid {SAGE};">
    <h5><span class="badge sage">보조정리 5</span> 억제 정리</h5>
    <span class="m">[B/2, B]</span> 내내 <span class="m">0 ≤ v<sub>i</sub> &lt; B</span>에 갇혀 있으면 <span class="m">v<sub>B</sub> ≤ 7B/8</span>. ‘00’이 없는 홀수 접두 <span class="m">n</span>으로 <span class="m">v<sub>P+M</sub> ≤ P+3M/4</span>를 귀납한다.
  </div>
</div>

<div class="pb"></div>

<h2><span class="num">4</span> 핵심 기제 3: 부호 점화식의 자기유사 하강 (명제 7)</h2>
<p>매개변수 <span class="m">K = 2<sup>k</sup></span>, <span class="m">U = 2<sup>K/2</sup></span>, <span class="m">e ∈ {0, 1}</span>에 대해 시각 <span class="m">t = U, U−1, …, 1</span> 순으로 다음 부호 점화식을 돌린다. <span class="m">P<sub>e</sub>(K)</span>는 구간 <span class="m">[−(8K)<sup>10</sup>, 20K]</span>의 <strong>모든 시작값이 같은 끝값</strong>에 도달한다는 명제다.</p>
<div class="eq">
  <div class="eq-body">
    y′ = F(y) − s(t−1) &nbsp;<span style="color:{MUTED}">(y ≥ 0)</span> &nbsp;&nbsp;|&nbsp;&nbsp;
    y′ = y + K − s(−1−y) − s(t−1+e) &nbsp;<span style="color:{MUTED}">(y &lt; 0)</span>
  </div>
  <span class="tag">signed</span>
</div>

<div class="fig">
  {svg_descent_timeline()}
  <div class="cap"><b>그림 8.</b> 명제 7의 3단계 하강 구조. 마지막 구간에서 z = y − K로 원점을 옮기는 순간 e가 사라지고, 절반 시각에서 정확히 P₀(K<sub>r</sub>)가 튀어나온다!</div>
</div>

<h2><span class="num">5</span> 핵심 기제 4: 세 블록 임베딩과 정량적 상계 (정리 1 · 명제 8)</h2>
<div class="fig">
  {svg_three_blocks()}
  <div class="cap"><b>그림 9.</b> 원 궤도에서의 세 블록 (c, c, c+1) 임베딩. 앞 두 블록이 모든 궤도를 좁은 띠(band)로 압축하고, 셋째 블록이 P₁(h)로 단 한 점에 합류시킨다.</div>
</div>

<div class="fig">
  {svg_prop8_ruler()}
  <div class="cap"><b>그림 10.</b> 명제 8의 비트 배치도. 고정 드리프트 b와 큰 X에 대해 4A ≤ M = ⌈log X⌉ &lt; 4·2<sup>2A</sup>인 최대 h를 고르고, X 바로 위에 세 블록을 비트 겹침 없이 배치한다.</div>
</div>

<div class="callout teal">
  <span class="ctitle">최종 정량 평가:</span>
  공통 방문점 <span class="m">J<sub>X</sub></span>는 <span class="m">N′ + 4A² &lt; Y + 2<sup>L</sup></span> 안에 들어간다. 따라서
  <span class="m">0 ≤ J<sub>X</sub> − X &lt; 2<sup>L+1</sup> ≤ 4X·2<sup>−p</sup> = 2<sup>b+6</sup> X·A·2<sup>−A</sup></span>.
  <span class="m">A &gt; (log M − 2)/2</span>이고 <span class="m">a·2<sup>−a</sup></span>는 감소하므로 <span class="hl-t">O<sub>b</sub>(X log log X / √log X)</span>를 얻는다!
</div>

<div class="pb"></div>

<h2><span class="num">6</span> 과탑의 주의 메모 · 함정 4선</h2>
<div class="grid2">
  <div class="card" style="background:{ROSE_LIGHT}; border-color:#FECDD3;">
    <h5 style="color:{ROSE};">함정 1 · F는 단조가 아니다</h5>
    <p><span class="m">F(7)=10 &gt; 9=F(8)</span>, <span class="m">F(15)=19 &gt; 17=F(16)</span>. 상계 비교에서는 반드시 누적 최댓값 <span class="m">G</span>를 써야 한다.</p>
  </div>
  <div class="card" style="background:{AMBER_LIGHT}; border-color:#FDE68A;">
    <h5 style="color:{AMBER};">함정 2 · 재표기 시 시계가 되돌아감</h5>
    <p><span class="m">(q+1)A−1−v′ = qA−1−(v′−A)</span>로 쓰면 물리적 걸음은 1회 썼지만 행 인덱스가 <span class="m">q</span>로 남아 다음 시계는 <span class="m">q−1</span>이 된다.</p>
  </div>
  <div class="card" style="background:{INDIGO_LIGHT}; border-color:#C7D2FE;">
    <h5 style="color:{INDIGO};">함정 3 · 띠(band) 음수 분기</h5>
    <p>띠에서 <span class="m">−h−1 ≤ y₀ &lt; 0</span>인 점은 물리적으로 <strong>둘째 블록의 끝</strong>이다. 첫 1보를 둘째 블록 규칙으로 계산해 <span class="m">j=1</span>에 들어가야 한다.</p>
  </div>
  <div class="card" style="background:{TEAL_LIGHT}; border-color:#99F6E4;">
    <h5 style="color:{TEAL};">함정 4 · P₁(h) 적용 시점</h5>
    <p>셋째 블록에서 <span class="m">t = 2<sup>h/2</sup></span> 갱신 <strong>직전</strong>부터 <span class="m">t = 2<sup>h/2</sup>, …, 1</span>을 적용한다. (끝점 <span class="m">y<sub>A</sub></span>가 블록 밖이어도 무관.)</p>
  </div>
</div>

<h2><span class="num">7</span> 유한 계산 7종 요약표 (매개변수 r 독립)</h2>
<table>
  <thead>
    <tr><th style="width:14%">검사</th><th style="width:38%">입력 영역</th><th style="width:48%">핵심 확인 결과</th></tr>
  </thead>
  <tbody>
    <tr><td><code>reverse</code></td><td>(H, b, N) 5쌍, 흡수 상태 N+1</td><td>고정 깊이 12 / 16 / 13 / 16 / 20 · 끝값 384 / 3898 / 1657 / 2681 / 10987</td></tr>
    <tr><td><code>forward</code></td><td>H = 2<sup>p</sup>, p = 2, …, 15</td><td>복귀 지수 5,6,7,9,10,11,12,14,15,16,17,18,19,21 · 모두 ≤ H³</td></tr>
    <tr><td><code>carry</code></td><td>32 ≤ k ≤ 4095 전수</td><td>M &lt; 4k · 둘째 부등식 최소 여유 <strong>12</strong> (최초 k=32)</td></tr>
    <tr><td><code>short</code></td><td>k &lt; 32 첫 손실 + (6,64,60) 역상</td><td>3,041건, 최대 지연 36, 예외 유일 (6,1,0), 선행자 최대 69</td></tr>
    <tr><td><code>cap</code></td><td>k = 16, 17 (n = 1 등가)</td><td>끝값 32,767 / 65,535 (≤ 3M/4 = 49,152 / 98,304)</td></tr>
    <tr><td><code>early</code></td><td>1 ≤ i ≤ 6, 0 ≤ v &lt; i (21건)</td><td>t &lt; 109 안에 v<sub>t</sub> ≥ t (t &lt; 56) 또는 −6 ≤ v<sub>t</sub> &lt; 0</td></tr>
    <tr><td><code>base</code></td><td>K=1024, e=0, [−4096, 8192]</td><td>t = 32768 … 22755 후 단일 집합 <strong>{{962}}</strong> (t=1에서 1058)</td></tr>
  </tbody>
</table>

<h2><span class="num">8</span> 독립 점검 노트</h2>
<div class="grid2">
  <div class="callout indigo" style="margin:0;">
    <span class="ctitle">보조정리 2 비율 서술 보정 (무해):</span><br/>
    원고는 <span class="m">p(7/4)<sup>p+2</sup> ≤ H/4</span>를 보이며 “<span class="m">2<sup>p−1</sup></span> 대비 0.077 미만”이라 적었으나, 보장 하한은 <span class="m">H/4 &gt; 2<sup>p−3</sup> = 2<sup>p−1</sup>/4</span>다. 실제로 <span class="m">2<sup>p−3</sup></span> 대비 <strong>0.3047 &lt; 1</strong> (<span class="m">2<sup>p−1</sup></span> 대비 0.0762 &lt; 0.25)이고 이후 감소하므로 부등식은 성립한다.
  </div>
  <div class="callout amber" style="margin:0;">
    <span class="ctitle">보조정리 4 최소 여유 · Lean 현황:</span><br/>
    <span class="m">a ≤ 56</span>을 유지할 때 일률적 정수 여유 최솟값은 <strong>13</strong>이다(원고 16은 충분).<br/>
    <code>drlake/DRCand.lean</code>은 2단계 진행 중이며 완결 후 <strong>Digest 1</strong>(압축 Lean 4)을 작성할 예정이다.
  </div>
</div>

</body>
</html>
"""

# ---------------------------------------------------------------------------
# Digest 3 HTML (Complete, self-contained human-followable proof note)
# ---------------------------------------------------------------------------
def build_digest3_html() -> str:
    return f"""<!DOCTYPE html>
<html lang="ko">
<head>
<meta charset="utf-8"/>
<title>A096303 완결형 압축 증명 (Digest 3)</title>
<style>
:root {{ --running-title: "A096303 완결형 압축 증명 · Digest 3"; }}
{COMMON_CSS}
body {{ font-size: 8.35pt; line-height: 1.48; }}
.eq {{ padding: 5px 10px; margin: 4.5px 0 5.5px 0; font-size: 9.1pt; }}
h2 {{ margin-top: 11px; margin-bottom: 5px; font-size: 11.2pt; }}
p {{ margin: 3px 0 4px 0; }}
li {{ margin-bottom: 2px; }}
</style>
</head>
<body>

<div class="cover">
  <div class="eyebrow">OEIS A096303 · Digest 3 · Complete Illustrated Proof</div>
  <h1>이진 디지털 강 합류 추측<br/>완결형 압축 증명 노트</h1>
  <p class="subtitle">
    A096303_candidate.tex의 보조정리 2–6, 명제 7, 정리 1, 명제 8을 생략 없이 따라가며<br/>
    한 줄씩 검증할 수 있도록 재배치하고 시각자료를 결합한 완결형 정리노트
  </p>
  <div class="meta-row">
    <span class="pill">완결 범위: 보조정리 2–6 → 명제 7 → 정리 1 → 명제 8</span>
    <span class="pill">비율 보정: H/4 &gt; 2<sup>p−3</sup> 반영</span>
    <span class="pill">최소 여유: 13 (a=57 반례 포함)</span>
  </div>
</div>

<h2><span class="num">0</span> 표기와 유한 입력 규약</h2>
<p>모든 구간은 정수 구간, 모든 로그는 밑 2다. <span class="m">s(x)</span>는 음이 아닌 정수 <span class="m">x</span>의 이진 자릿수 합(<span class="m">s(0)=0</span>), <span class="m">F(x)=x+s(x)</span>, <span class="m">T<sub>c</sub>(x)=F(x)+c</span>, <span class="m">G(x)=max<sub>0≤u≤x</sub> F(u)</span> (<span class="m">x≥0</span>), <span class="m">bits(N)=1+⌊log N⌋</span> (<span class="m">N≥1</span>)로 둔다. 탑 수열은 <span class="m">K<sub>0</sub>=1024</span>, <span class="m">K<sub>r+1</sub>=2<sup>K<sub>r</sub>+1</sup></span>이다.</p>

<div class="eq">
  <div class="eq-body">v<sub>i+1</sub> = F(v<sub>i</sub>) + 1 − s(i)</div>
  <span class="tag">(★) 대각선 식</span>
</div>

<table>
  <thead><tr><th style="width:13%">유한 입력</th><th style="width:45%">정확한 정의 (매개변수 r 독립)</th><th style="width:42%">확인 결과 (verify.py)</th></tr></thead>
  <tbody>
    <tr><td><code>reverse</code></td><td>(H,b,N)에서 상태 H,…,N + 흡수 상태 N+1. m=bits(N)+b, 초기 D<sub>j</sub>(x)=min(N+1, max(H, G(max(x,H))+b−j)), 갱신 D<sub>j</sub>←D<sub>j</sub>∘D<sub>min(j+1,m)</sub></td><td>(128,1,512): 깊이12, 끝값384 · (128,2,4096): 깊이16, 3898<br/>(1025,1,1844): 깊이13, 1657 · (2050,1,8192): 깊이16, 2681 · (1028,2,65536): 깊이20, 10987</td></tr>
    <tr><td><code>forward</code></td><td>H=2<sup>p</sup> (2≤p≤15), Z<sub>0</sub>=H, Z<sub>i+1</sub>=max(H, G(Z<sub>i</sub>)−s(i))</td><td>Z<sub>2ʲ</sub>=H 및 도중 ≤H³; j = 5,6,7,9,10,11,12,14,15,16,17,18,19,21</td></tr>
    <tr><td><code>carry</code></td><td>32≤k≤4095, 식 (R)의 최댓값 M과 끝값 R*</td><td>M &lt; 4k, 2k − R* − 2·bits(M) − 4 ≥ 12</td></tr>
    <tr><td><code>short</code></td><td>k&lt;32, 1≤u≤min(k,2<sup>k</sup>), 0≤z&lt;min(k+1,2<sup>k</sup>) 첫 손실 + (6,64,60) [0,128) 역상 8단계</td><td>3,041건 두 블록 내 유지, 지연 ≤36, 예외 (6,1,0) 유일; t=63..56 역상 {{64}},{{66}},{{67,68}},{{67,68}},{{69}},{{69}},{{69}},∅</td></tr>
    <tr><td><code>cap</code></td><td>k=16, 17, 식 (cap-z)를 j=0,…,2<sup>k</sup>−1 실행</td><td>끝값 32,767 / 65,535 (≤ 3·2<sup>k</sup>/4)</td></tr>
    <tr><td><code>early</code></td><td>1≤i≤6, 0≤v&lt;i (21건)에서 (★) 실행</td><td>t&lt;109에서 v<sub>t</sub>≥t (t&lt;56) 또는 −6≤v<sub>t</sub>&lt;0</td></tr>
    <tr><td><code>base</code></td><td>K=1024, e=0, y∈[−4096, 8192], t=32768,…,22755</td><td>결과 집합 {{962}}</td></tr>
  </tbody>
</table>

<div class="callout teal">
  <span class="ctitle">증명 의존 한눈에 보기:</span>
  아래 그림처럼 모든 보조정리가 순환 없이 위에서 아래로 쌓인다. <span class="m">F</span>는 비단조이므로 상계 비교는 언제나 <span class="m">G</span>로 수행한다.
</div>

<div class="fig">
  {svg_architecture()}
  <div class="cap"><b>그림 1.</b> 전체 증명 의존 관계도.</div>
</div>

<h2><span class="num">1</span> 분할식과 두 단조 비교 (보조정리 2 · 3 · 6)</h2>
<p>양의 정수 <span class="m">P</span>가 <span class="m">2<sup>a</sup></span>의 배수이고 <span class="m">0 ≤ z &lt; 2<sup>a</sup></span>이면, <span class="m">u ∈ [0, z]</span>에서 <span class="m">s(P+u)=s(P)+s(u)</span>이므로 다음 <strong>분할식</strong>이 성립한다. 또한 바닥 <span class="m">H</span>를 둔 단조 과정은 중간 시점에도 항상 <span class="m">H</span> 이상이므로, 더 작은 궤도가 바닥 아래로 내려갈 때마다 상계 과정을 바닥에서 무료 재시작할 수 있다.</p>
<div class="eq">
  <div class="eq-body">G(P + z) = max{{ G(P − 1), &nbsp;P + s(P) + G(z) }}</div>
  <span class="tag">(pivot)</span>
</div>

<div class="fig">
  {svg_F_vs_G()}
  <div class="cap"><b>그림 2.</b> F(x)의 비단조성(붉은 구간)과 G(x)의 단조성 및 P=16에서의 분할식 적용.</div>
</div>

<div class="lemma-box indigo">
  <div class="lhead"><span>보조정리 2 · 역순 비교</span><span>R<sub>b</sub>(H)</span></div>
  <div class="lbody">
    <span class="m">H ≥ 2</span>, 정수 <span class="m">b</span>에 대해 <span class="m">Y<sub>0</sub>=H</span>에서 <span class="m">i=2<sup>n</sup>−1, …, 0</span> 순으로 <span class="m">Y ← max{{H, G(Y)+b−s(i)}}</span> (rev)를 적용한다. 모든 <span class="m">n ≥ 0</span>의 초깃값·중간값·끝값 상한을 <span class="m">R<sub>b</sub>(H)</span>라 하자.<br/>
    <strong>(1)</strong> <span class="m">p=⌈log H⌉ ≥ 64, b ≤ 2 ⇒ R<sub>b</sub>(H) ≤ 2<sup>H/4</sup></span>. &nbsp;
    <strong>(2)</strong> <code>reverse</code> 표 5건: <span class="m">R<sub>1</sub>(128)≤512, R<sub>2</sub>(128)≤4096, R<sub>1</sub>(1025)≤1844, R<sub>1</sub>(2050)≤8192, R<sub>2</sub>(1028)≤65536</span>. &nbsp;
    <strong>(3)</strong> <span class="m">2 ≤ H ≤ 2<sup>63</sup> ⇒ R<sub>1</sub>(H) ≤ max(8192, 2H)+4096</span>.
  </div>
</div>

<div class="proof-head">증명</div>
<p><strong>(1)</strong> <span class="m">u ≤ 2<sup>p</sup> ⇒ s(u) ≤ p</span>이므로 <span class="m">G(H) ≤ H+p</span>. 따라서 <span class="m">b=−p</span>에서는 항상 바닥에 머물며 <span class="m">R<sub>−p</sub>(H)=H ≤ 2<sup>p</sup></span>. 귀납으로 <span class="m">R<sub>b−1</sub>(H) ≤ 2<sup>l</sup></span> (<span class="m">l ≥ p ≥ 64</span>)이라 두고 <span class="m">n<sub>0</sub> = ⌈3l/2⌉+5</span>를 잡는다. <span class="m">n ≥ n<sub>0</sub></span>에서 계수 <span class="m">b</span>로 <span class="m">H</span> 출발 과정과 <span class="m">[H, 2<sup>l</sup>]</span> 출발 상측 과정을 비교하면, <span class="m">i=2<sup>n</sup>−1−j</span>에서 <span class="m">s(i)=n−s(j)</span>. <span class="m">Y ≤ 2<sup>l</sup></span>인 동안 <span class="m">G(Y) ≤ Y+l</span>, <span class="m">b ≤ 2</span>이므로 증가량은 최대 <span class="m">l+2−n+s(j)</span>다. 길이 <span class="m">a ≤ 2<sup>l</sup></span> 접두 <span class="m">0,…,a−1</span>에서 <span class="m">l</span>개 비트 각각은 절반 이하만 1이므로 <span class="m">∑<sub>j&lt;a</sub> s(j) ≤ la/2</span>. 따라서 바닥 도달 전 첫 <span class="m">a ≤ 2<sup>l</sup></span>걸음의 총 증가량은</p>
<div class="eq">
  <div class="eq-body">a(l + 2 − n) + ∑<sub>j&lt;a</sub> s(j) ≤ a(3l/2 + 2 − n) ≤ −3a.</div>
  <span class="tag">수렴·상한</span>
</div>
<p>이 식은 상측 과정이 <span class="m">2<sup>l</sup></span>을 넘지 못함(첫 초과 모순)과 <span class="m">2<sup>l</sup></span>걸음 안에 <span class="m">H</span>에 도달해 일치함(미도달 시 <span class="m">Y<sub>2<sup>l</sup></sub> ≤ 2<sup>l</sup>−3·2<sup>l</sup> &lt; H</span>)을 동시에 보장한다. 깊이 <span class="m">n+1</span> 단어는 계수 <span class="m">b−1</span> 단어 뒤에 계수 <span class="m">b</span> 단어를 이은 것이므로, <span class="m">n ≥ n<sub>0</sub></span>에서는 새 최댓값이 <span class="m">2<sup>l</sup></span>과 깊이 <span class="m">n</span>까지의 최댓값을 넘지 않는다. 깊이 <span class="m">n ≤ n<sub>0</sub></span>에서는 <span class="m">Y &lt; 2<sup>2n<sub>0</sub></sup></span>인 동안 증가량 <span class="m">≤ 2n<sub>0</sub>+2</span>, <span class="m">H &lt; 2<sup>n<sub>0</sub></sup></span>이므로 첫 초과 논법으로</p>
<div class="eq">
  <div class="eq-body">Y ≤ H + (2n<sub>0</sub>+2)2<sup>n<sub>0</sub></sup> &lt; (2n<sub>0</sub>+3)2<sup>n<sub>0</sub></sup> ≤ 2<sup>l′</sup>, &nbsp;&nbsp; l′ = n<sub>0</sub> + ⌈log(2n<sub>0</sub>+3)⌉ ≤ 7l/4.</div>
  <span class="tag">지수 성장</span>
</div>
<p>(<span class="m">l ≥ 64</span>에서 <span class="m">2n<sub>0</sub>+3 ≤ 4l</span>이므로 <span class="m">7.5+⌈log l⌉ ≤ 0.25l</span> 확인: <span class="m">l=64</span>에서 <span class="m">13.5 ≤ 16</span>, 이후 증가.) <span class="m">b=−p</span>에서 <span class="m">b=2</span>까지 <span class="m">p+2</span>회 반복하면 지수는 <span class="m">≤ p(7/4)<sup>p+2</sup></span>. <span class="m">H &gt; 2<sup>p−1</sup> ⇒ H/4 &gt; 2<sup>p−3</sup></span>이며, <span class="m">p=64</span>에서 비율은 <strong>0.3047 &lt; 1</strong> (<span class="m">2<sup>p−1</sup></span> 대비 0.0762 &lt; 0.25)이고 계수 <span class="m">(1+1/p)(7/8) &lt; 1</span>로 계속 감소하므로 <span class="m">R<sub>2</sub>(H) ≤ 2<sup>H/4</sup></span>.</p>

<div class="fig">
  {svg_rev_ratio()}
  <div class="cap"><b>그림 3.</b> 보조정리 2 비율 보정 확인. 보장 하한 H/4 &gt; 2<sup>p−3</sup> 대비 p=64에서 0.305 &lt; 1로 여유 있게 성립한다.</div>
</div>

<p><strong>(2)</strong> 상태 <span class="m">H,…,N</span>에 흡수 상태 <span class="m">N+1</span>을 추가하고 <span class="m">m=bits(N)+b</span>로 둔다. <span class="m">j=m</span>의 계수는 <span class="m">−bits(N)</span>이라 <span class="m">x ≤ N</span>에서 <span class="m">G(x)−bits(N) ≤ x</span>이므로 더 작은 계수 전체의 단조 상계다. <code>reverse</code>가 <span class="m">D<sup>(d+1)</sup>=D<sup>(d)</sup></span>와 깊이 <span class="m">0…d</span>의 <span class="m">D<sub>j</sub>(H) ≤ N</span>을 확인하면, 귀납과 흡수성으로 모든 깊이·모든 중간값이 <span class="m">≤ N</span>.</p>

<div class="fig">
  {svg_rev_table_doubling()}
  <div class="cap"><b>그림 4.</b> 유한 역순 표의 배증 합성 및 흡수 상태 N+1을 통한 중간 넘침 검출 원리.</div>
</div>

<p class="clearfix"><strong>(3)</strong> <span class="m">P</span>를 <span class="m">max(8192, H)</span> 이상의 최소 2의 거듭제곱이라 두면 <span class="m">P ≤ 2<sup>63</sup></span>, <span class="m">G(P−1) = P−1+log P &lt; P+64</span>, <span class="m">s(P)=1</span>. <span class="m">Y=P+x</span> (<span class="m">0≤x&lt;P</span>)에서 (pivot) 적용 시 <span class="m">G(P+x)+1−s(i)−P ≤ max{{128, G(x)+2−s(i)}}</span> (아래 교차도 <span class="m">&lt; 65 ≤ 128</span>). 따라서 초과량은 <span class="m">R<sub>2</sub>(128) ≤ 4096 &lt; P</span>로 (pivot)이 내내 유효하며 <span class="m">P ≤ max(8192, 2H)</span>에서 결론을 얻는다. <span class="qed">□</span></p>

<div class="lemma-box">
  <div class="lhead"><span>보조정리 3 · 정방향 비교 &amp; 늦은 진입</span><span>Z<sub>i</sub> ≤ H³</span></div>
  <div class="lbody">
    <span class="m">H=2<sup>p</sup></span> (<span class="m">p≥2</span>), <span class="m">Z<sub>0</sub>=H</span>, <span class="m">Z<sub>i+1</sub>=max{{H, G(Z<sub>i</sub>)−s(i)}}</span>이면 모든 <span class="m">i≥0</span>에서 <span class="m">Z<sub>i</sub> ≤ H³</span>.
  </div>
</div>

<div class="proof-head">증명</div>
<p><span class="m">2 ≤ p ≤ 15</span>는 <code>forward</code>로 <span class="m">Z<sub>2ʲ</sub>=H</span> 및 도중 <span class="m">≤ H³</span>을 확인한다. <span class="m">[2<sup>j</sup>, 2<sup>j+1</sup>)</span>에서는 <span class="m">s(2<sup>j</sup>+t)=1+s(t)</span>로 매번 1을 더 빼므로 배증할 때마다 같은 상계와 복귀가 유지된다. <span class="m">p ≥ 16</span>은 <span class="m">p</span>에 대한 귀납으로 보인다.</p>
<div class="eq">
  <div class="eq-body">P = 2<sup>3p−1</sup>, &nbsp; J = 3p−1−⌈log(8p)⌉, &nbsp; p′ = ⌈log(3p)⌉, &nbsp; H′ = 2<sup>p′</sup>, &nbsp; L = 2<sup>3p′</sup>.</div>
  <span class="tag">매개변수</span>
</div>
<ul>
  <li><span class="m">i ≤ 2<sup>J</sup></span>: <span class="m">Z &lt; P</span>인 동안 증가량 <span class="m">≤ 3p−1 &lt; 3p</span>, <span class="m">H + 3p·2<sup>J</sup> ≤ (2<sup>1−2p</sup> + 3/8)P &lt; P</span>이므로 첫 초과 없음(<span class="m">Z<sub>2<sup>J</sup></sub> &lt; P+H′</span>).</li>
  <li><span class="m">i = 2<sup>j</sup>+t</span> (<span class="m">0≤t&lt;2<sup>j</sup>, j≥J</span>): <span class="m">Z<sub>2<sup>j</sup></sub> ≤ P+H′</span> 출발. <span class="m">s(2<sup>j</sup>+t)=1+s(t)</span>가 <span class="m">s(P)=1</span>을 상쇄하고 <span class="m">G(P−1)−P−1=3p−3 &lt; H′</span>이므로 초과량 <span class="m">Z<sub>i</sub>−P</span>는 바닥 <span class="m">H′</span>의 작은 과정에 지배된다. 귀납 가정(<span class="m">2 ≤ p′ &lt; p</span>)으로 <span class="m">≤ L</span>.</li>
  <li>지수 조건: <span class="m">p=16</span>에서 <span class="m">J=40 ≥ 37=6p′+1</span>; <span class="m">p ≥ 17</span>에서는 <span class="m">3p−12−7log p−6log 3</span>이 <span class="m">p=17</span>에서 <span class="m">0.88 &gt; 0</span>이고 증가하므로 항상 <span class="m">J ≥ 6p′+1</span>. 특히 <span class="m">3p′ &lt; J &lt; 3p−1 ⇒ L &lt; P</span>, <span class="m">P+L &lt; 2P = H³</span>.</li>
  <li class="clearfix">마지막 <span class="m">L</span>걸음(<span class="m">t ∈ [2<sup>j</sup>−2<sup>3p′</sup>, 2<sup>j</sup>−1]</span>): 상위 <span class="m">j−3p′</span>비트가 모두 1이라 <span class="m">s(t) ≥ j−3p′ ≥ 3p′+1</span>. <span class="m">H′ &lt; W ≤ L</span>에서 <span class="m">G(W)−s(t) ≤ W−1</span>이므로 바닥 <span class="m">H′</span>로 복귀해 다음 구간을 동일 가정으로 시작한다. <span class="qed">□</span></li>
</ul>

<div class="callout indigo">
  <span class="ctitle">따름정리 (늦은 진입):</span>
  (★)에서 <span class="m">i=2<sup>j</sup>+t</span> (<span class="m">0≤t&lt;2<sup>j</sup></span>)로 쓰면 <span class="m">v<sub>i+1</sub>=F(v<sub>i</sub>)−s(t)</span>. <span class="m">H=2<sup>p</sup>, j ≥ 6p+3</span>일 때 <span class="m">[0,H]</span> 시작·재시작은 음수가 될 때까지 <span class="m">v ≤ H³</span>이다. 마지막 <span class="m">H³+1</span>개 인덱스에서 <span class="m">s(t) ≥ j−3p−1 ≥ 3p+2</span>(<span class="m">t=2<sup>j</sup>−2<sup>3p</sup>−1</span>도 <span class="m">s(t)=j−1</span>)이므로 <strong>끝 한 걸음 전</strong>에도 바닥 <span class="m">H</span> 이하로 복귀한다. <span class="m">p ≤ 15</span>에서도 <span class="m">j</span>가 표 지수 이상이면 끝점 복귀가 성립한다.
</div>

<div class="fig">
  {svg_forward_exps()}
  <div class="cap"><b>그림 5.</b> <code>forward</code> 표의 첫 바닥 복귀 지수 j (p = 2…15).</div>
</div>

<div class="lemma-box indigo">
  <div class="lhead"><span>보조정리 6 · 특수 바닥</span><span>k = K<sub>r</sub> + 1</span></div>
  <div class="lbody">
    <span class="m">k = K<sub>r</sub> + 1</span> (<span class="m">r ≥ 0</span>)이면 <span class="m">R<sub>1</sub>(k) ≤ 1.8k</span> 및 <span class="m">R<sub>1</sub>(2k) ≤ 12k</span>이다.
  </div>
</div>
<p class="clearfix"><span class="proof-head">증명</span> &nbsp; <span class="m">r=0</span> (<span class="m">k=1025</span>)은 표의 <span class="m">1844 ≤ 1845=1.8·1025</span>, <span class="m">8192 ≤ 12300=12·1025</span>. <span class="m">r ≥ 1</span>이면 <span class="m">k=2<sup>u</sup>+1</span> (<span class="m">u=1025</span> 또는 <span class="m">u ≥ 2<sup>1025</sup></span>). 피벗을 각각 <span class="m">P=2<sup>u</sup>, 2<sup>u+1</sup></span>로 두면 <span class="m">G(P−1)−P+1</span>은 <span class="m">u, u+1</span>, 초기 초과량은 <span class="m">1, 2</span>라 둘 다 바닥 <span class="m">u+3</span>, 계수 2 역순 과정에 지배된다. 보조정리 2로 그 상계는 <span class="m">65536</span> (<span class="m">u=1025</span>) 또는 <span class="m">2<sup>(u+3)/4</sup></span> (<span class="m">u ≥ 2<sup>1025</sup></span>)이며 모두 <span class="m">2<sup>u</sup></span>보다 작다. 따라서 <span class="m">2<sup>u</sup>+65536&lt;1.8k, 2<sup>u+1</sup>+65536&lt;12k</span> 및 큰 <span class="m">u</span>의 동일 부등식이 성립한다. <span class="qed">□</span></p>

<h2><span class="num">2</span> 대각선 복귀와 구간 억제 (보조정리 4 · 5)</h2>
<p><span class="m">B=2<sup>m</sup></span> (<span class="m">m≥32</span>)에서 (★)를 <span class="m">[0,B)</span> 첫 이탈 또는 시각 <span class="m">B</span>까지 본다. <span class="m">v<sub>i</sub> &gt; i</span>이면 최상위 차이 비트를 <span class="m">k</span>라 두어 <span class="m">C=P·2<sup>k</sup>&lt;B</span> (<span class="m">P</span> 홀수), <span class="m">i=C−u</span> (<span class="m">1≤u≤2<sup>k</sup></span>), <span class="m">v<sub>i</sub>=C+z</span> (<span class="m">0≤z&lt;2<sup>k</sup></span>), <span class="m">r<sub>i</sub>=C−v<sub>i</sub></span>로 쓴다. <span class="m">s(P−1)=s(P)−1</span>과 보수 항등식으로 <span class="m">[C−2<sup>k</sup>, C+2<sup>k</sup>)</span> 안에서 세 식을 얻는다.</p>
<div class="eq">
  <div class="eq-body" style="text-align:left; font-size:9pt;">
    (cliff) &nbsp; <span class="m">i=C−u, v<sub>i</sub>=C+z</span> &nbsp;⇒&nbsp; <span class="m">r<sub>i+1</sub> = k − 2 − s(u−1) − F(z)</span><br/>
    (below) &nbsp; <span class="m">i=C−u, 1≤r<sub>i</sub>≤2<sup>k</sup></span> &nbsp;⇒&nbsp; <span class="m">r<sub>i+1</sub> = F(r<sub>i</sub>−1) − s(u−1)</span><br/>
    (after) &nbsp; <span class="m">i=C+j, 0≤j&lt;2<sup>k</sup></span> &nbsp;⇒&nbsp; <span class="m">r<sub>i+1</sub> = r<sub>i</sub>−k+s(r<sub>i</sub>−1)+s(j)</span> (<span class="m">r<sub>i</sub>&gt;0</span>), &nbsp; <span class="m">r<sub>i</sub>−1−s(−r<sub>i</sub>)+s(j)</span> (<span class="m">r<sub>i</sub>≤0</span>)
  </div>
  <span class="tag">국소 3식</span>
</div>

<div class="lemma-box amber">
  <div class="lhead"><span>보조정리 4 · 대각선 복귀</span><span>예외 1건 배제</span></div>
  <div class="lbody">
    <span class="m">0 ≤ a &lt; B</span>, <span class="m">a ≤ v<sub>a</sub> &lt; B</span>이고 <strong><span class="m">a ≤ 56</span> 또는 <span class="m">v<sub>a</sub> ≥ a + 16</span></strong>이면, <span class="m">[0,B)</span>의 첫 이탈은 시각 <span class="m">i ≤ B</span>의 상단 이탈(<span class="m">v<sub>i</sub> ≥ B</span>)이다.<br/>
    <span class="small">※ 보조 확인: a ≤ 56을 유지할 때 일률적 정수 여유 최솟값은 <strong>13</strong> (a=57, v<sub>a</sub>=69는 v<sub>64</sub>=60, v<sub>994</sub>=−3으로 실패).</span>
  </div>
</div>

<div class="fig">
  {svg_diag_cliff()}
  <div class="cap"><b>그림 6.</b> 큰 올림(k ≥ 32) 우선 구간의 경계 C 통과 및 C+5 이내 체크포인트 복귀 구조.</div>
</div>

<div class="proof-head">증명</div>
<p><span class="m">v<sub>i</sub> ≥ i</span>인 시각을 <strong>체크포인트</strong>라 부른다. <span class="m">v<sub>i</sub>=i</span>는 대각선을 따르고 보통 한 걸음은 <span class="m">v<sub>i</sub>+1−s(i) ≥ 1</span>이라 하단 이탈이 없다. <span class="m">v<sub>i</sub> &gt; i</span>에서 위 <span class="m">k, C, u, z</span>를 잡는다.</p>

<h4>(a) 큰 올림 (k ≥ 32): 우선 규칙</h4>
<p><span class="m">u ≤ k+16</span>이고 <span class="m">v<sub>i+1</sub> &lt; C</span>이면 건너뛰고 아래 체크포인트로 간다(그 외에는 <span class="m">v<sub>i+1</sub> ≥ C ≥ i+1</span> 또는 <span class="m">r<sub>i+1</sub> ≤ k−2 &lt; u−1</span>로 <span class="m">i+1</span>이 체크포인트). <span class="m">R=0</span>에서 <span class="m">j=k+15,…,0</span> 순으로 <span class="m">R ← max{{k−2, G(max(0, R−1))}}−s(j)</span> (R)을 돌린 최댓값 <span class="m">M</span>, 끝값 <span class="m">R*</span>에 대해 다음을 주장한다.</p>
<div class="eq">
  <div class="eq-body">M &lt; 4k, &nbsp;&nbsp;&nbsp;&nbsp; R* + 2·bits(M) + 4 ≤ 2k.</div>
  <span class="tag">(gap)</span>
</div>
<ul>
  <li><span class="m">32 ≤ k &lt; 4096</span>: <code>carry</code>로 직접 확인(둘째 부등식 최소 여유 12).</li>
  <li><span class="m">k ≥ 4096</span>: <span class="m">D ≥ k</span>를 <span class="m">2<sup>d</sup></span> 또는 <span class="m">3·2<sup>d−1</sup></span> 꼴 최솟값으로 둔다(<span class="m">D ≤ 1.5k, s(D) ≤ 2, 2<sup>ν<sub>2</sub>(D)</sup> ≥ D/3</span>). <span class="m">H=⌈log k⌉+3</span>에서 <span class="m">(k−2)−1−D &lt; H</span>, <span class="m">G(D−1)−1−D = d−2 ≤ H</span>이므로 초과량 <span class="m">R−1−D</span>는 바닥 <span class="m">H</span>, 계수 1 역순 과정에 지배된다. <span class="m">H≤128</span>이면 <span class="m">512 ≤ k/8</span>; <span class="m">128&lt;H≤2<sup>63</sup></span>이면 <span class="m">k&gt;2<sup>125</sup></span>라 <span class="m">max(8192,2H)+4096&lt;k/8</span>; <span class="m">H&gt;2<sup>63</sup></span>이면 <span class="m">2<sup>H/4</sup>&lt;k/8</span>. 항상 초과량 <span class="m">≤ k/8 &lt; D/3 ≤ 2<sup>ν<sub>2</sub>(D)</sup></span>로 (pivot) 유효, <span class="m">M ≤ 1.625k+1 &lt; 4k</span>, <span class="m">0.375k ≥ 2·bits(M)+5</span> (<span class="m">k=4096: 1536≥31</span>).</li>
</ul>

<div class="fig">
  {svg_carry_slack()}
  <div class="cap"><b>그림 7.</b> 실제 계산된 큰 올림 둘째 부등식 여유(k = 32…160). k=32에서 최솟값 12를 찍고 선형적으로 급증한다.</div>
</div>

<p>우선 구간은 (cliff)·(below) 모두 (R) 이하라 <span class="m">r<sub>C</sub> ≤ R*</span>, 왼쪽 편차 <span class="m">&lt; 4k</span>. 오른쪽 진입 시 증가 <span class="m">≤ k+1</span>, 이후 <span class="m">C</span>까지 한 걸음 증가 <span class="m">≤ k+2</span>라 <span class="m">z<sub>C</sub> ≤ (k+15)(k+2) &lt; 2<sup>k</sup></span>, <span class="m">B−C ≥ 2<sup>k</sup> &gt; 5</span>이므로 <span class="m">C+5 &lt; B</span>이고 5걸음 모두 <span class="m">(C−2<sup>k</sup>, C+2<sup>k</sup>) ⊆ (0, B)</span> 안이다. 체크포인트 판별: ① <span class="m">r<sub>C</sub>≤0 ⇒ C</span>. ② <span class="m">r<sub>C</sub>&gt;0</span>이면 <span class="m">r<sub>C+1</sub>=r<sub>C</sub>−k+s(r<sub>C</sub>−1) ≤ R*−k+bits(M)</span>: 음수면 <span class="m">C+1</span>, 양수면(<span class="m">r<sub>C+1</sub>&lt;r<sub>C</sub>≤M</span>) <span class="m">r<sub>C+2</sub> ≤ R*−2k+2·bits(M)+1 ≤ −3</span>이라 <span class="m">C+2</span>, <span class="m">0</span>이면 <span class="m">j=1,2,3,4</span>에서 <span class="m">r</span>이 <span class="m">0,0,1,2−k</span> (<span class="m">≤ −30 &lt; −5</span>)라 <span class="m">C+5</span>.</p>

<h4>(b) 작은 올림 (k &lt; 32) &nbsp;·&nbsp; (c) 유일한 예외 배제</h4>
<p><span class="m">v<sub>i+1</sub>&lt;i+1</span>일 때만 건너뛴다. (cliff)에서 <span class="m">u−1 &lt; k−2−z ⇒ u+z ≤ k−2</span> (<span class="m">k≥3, u,z≤k</span>). <span class="m">C−2<sup>k</sup></span>는 <span class="m">2<sup>k+1</sup></span>의 배수라 두 블록 안에서 빼도 불변. <code>short</code>는 3,041건 모두 두 블록 내 지연 <span class="m">i−v≤36</span>, <span class="m">C+5&lt;B</span> (<span class="m">2<sup>k</sup>≥8&gt;5</span>) 내 회복을 확인하며 <strong>예외 <span class="m">(k,u,z)=(6,1,0), r<sub>C</sub>=4</span></strong>만 남긴다.</p>

<div class="fig">
  {svg_exception_tree()}
  <div class="cap"><b>그림 8.</b> 예외 (6, 1, 0)의 8단계 역상 추적과 최소 여유 13 검증.</div>
</div>

<p>예외가 발생했다면 <span class="m">C≡64 (mod 128)</span>, 체크포인트 <span class="m">C−1</span>을 검사했고(<span class="m">v<sub>C−1</sub>=C</span>), <span class="m">D=C−64</span> 기준 <span class="m">v<sub>C</sub>−D=60</span>이다. <span class="m">t=63…56</span> 역상은 모두 <span class="m">[60,69]</span> 안이며 <span class="m">t=56</span>에서 공집합이다. <span class="m">a≤C−8</span>이면 <span class="m">v<sub>C−8</sub>∉[D,D+128)</span>; <span class="m">a&gt;C−8</span>이면 <span class="m">a≥C−7≥57&gt;56</span>이므로 가정상 <span class="m">v<sub>a</sub>≥a+16≥D+73&gt;D+69</span>라 역상에 못 든다. 따라서 <span class="m">e∈[C−8,C−2]</span> (<span class="m">e≥a</span>)가 존재해 <span class="m">v<sub>e</sub>∉[D,D+128)</span>, <span class="m">D+60≤v<sub>e+1</sub>≤D+69</span> (escape)를 만족한다(<span class="m">e=C−1</span>은 <span class="m">v<sub>C−1</sub>=D+64</span>라 제외).</p>
<ol>
  <li><strong>이전 큰 우선 구간 내부 불가:</strong> 끝점이 <span class="m">[e+1,C−1]</span>에 있어야 하나, 큰 구간 끝점은 <span class="m">mod 128</span>로 <span class="m">{{0,1,2,5}}</span>인 반면 <span class="m">e+1≡57…63</span>.</li>
  <li><strong>이전 작은 건너뛰기 내부 불가:</strong> 거기선 <span class="m">0&lt;e−v<sub>e</sub>≤36</span>이지만 (escape)에서는 <span class="m">e−v<sub>e</sub>&lt;0</span> 또는 <span class="m">&gt;56</span>.</li>
  <li class="clearfix"><strong>검사한 체크포인트 불가:</strong> <span class="m">v<sub>e</sub>≥e&gt;D</span>이므로 <span class="m">v<sub>e</sub>≥D+128=C+64</span>. <span class="m">(e,v<sub>e</sub>)</span>의 경계 <span class="m">C′</span>는 <span class="m">k′=6</span>이면 <span class="m">C′=C</span>(<span class="m">v<sub>e</sub>&lt;C+64</span> 모순), <span class="m">k′≥7</span>이면 <span class="m">128|C′, C′&gt;e≥C−8</span>이라 <span class="m">C′≥C+64</span>. 그러면 <span class="m">v<sub>e+1</sub>≤C+5</span>에서 <span class="m">59≤C′−v<sub>e+1</sub>≤k′−2 ⇒ k′≥61</span>, <span class="m">C′−C≤k′+3</span>, <span class="m">u′=C′−e≤k′+11≤k′+16</span>, <span class="m">v<sub>e+1</sub>&lt;C′</span>. 우선 규칙이 <span class="m">C′≥C+64</span>까지 건너뛰었을 것이므로 <span class="m">C−1</span>을 검사했다는 전제에 모순! 고로 시각 <span class="m">B</span> 안에 상단 이탈한다. <span class="qed">□</span></li>
</ol>

<div class="lemma-box sage">
  <div class="lhead"><span>보조정리 5 · 구간 억제</span><span>v<sub>B</sub> ≤ 7B/8</span></div>
  <div class="lbody">
    <span class="m">m ≥ 32</span>, <span class="m">B=2<sup>m</sup></span>. 구간 <span class="m">B/2 ≤ i ≤ B</span> 내내 <span class="m">0 ≤ v<sub>i</sub> &lt; B</span>이면 <span class="m">v<sub>B</sub> ≤ 7B/8</span>이다.
  </div>
</div>

<div class="proof-head">증명</div>
<p>보조정리 4로 내내 <span class="m">v<sub>i</sub> &lt; i+16</span>. <span class="m">M=2<sup>k</sup></span> (<span class="m">k≥16</span>), <span class="m">P=nM</span> (<span class="m">n</span> 홀수, 이진 표기에 <code>00</code> 없음)에 대해 <span class="m">[P,P+M]⊆[B/2,B] ⇒ v<sub>P+M</sub>≤P+3M/4</span> (mid)를 귀납으로 보인다.</p>
<p><strong>최댓값 식:</strong> <span class="m">G(P−1)=P−1+s(n)−1+k</span>. 마지막 블록은 <span class="m">P−1</span>이 달성. <span class="m">d≥2</span>블록 앞 <span class="m">n−d</span>는 <span class="m">l=⌈log(d+1)⌉, n=q·2<sup>l</sup>+r</span>로 쓰면 빌림 시 <span class="m">q</span>의 끝 0이 최대 하나라 <span class="m">s(q−1)≤s(q)</span> (아래 그림 9). 따라서 <span class="m">s(n−d)≤s(n)+l</span>이고 거리 손실 <span class="m">(d−1)M≥l+1</span>이 상쇄한다.</p>

<div class="fig">
  {svg_borrow_no00()}
  <div class="cap"><b>그림 9.</b> ‘00’이 없는 홀수 n의 빌림 성질: s(n−d) ≤ s(n)+l.</div>
</div>

<p><strong>기저 (k=16, 17):</strong> 먼저 <span class="m">P≤i&lt;P+M ⇒ v<sub>i</sub>&lt;i</span>. 아니면 <span class="m">i</span>에서 보조정리 4를 시작할 때 유일한 장애물은 <span class="m">e&lt;i</span>인 예외 <span class="m">C≡64 (mod 128)</span>의 (escape)다. <span class="m">C−1≥i≥P</span>에서 <span class="m">C≥P+64</span>, <span class="m">C−8≤e&lt;P+M</span>에서 <span class="m">C≤P+M−64</span>라 <span class="m">e∈[P+56,P+M−65]⊆[B/2,B]</span>. <span class="m">v<sub>e</sub>≥D+128</span>은 <span class="m">v<sub>e</sub>&lt;e+16&lt;D+80</span>과 모순; <span class="m">v<sub>e</sub>&lt;D</span>이면 <span class="m">v<sub>e</sub>&lt;P</span>(<span class="m">G(P−1)</span>식)나 <span class="m">P≤v<sub>e</sub>&lt;D</span>(<span class="m">s(v<sub>e</sub>)≤s(n)+k</span>) 모두 <span class="m">s(e)≥s(n)</span> 덕분에 <span class="m">v<sub>e+1</sub>≤D+k≤D+17&lt;D+60</span> 모순. 이제 <span class="m">z<sub>0</sub>=−1</span>에서 <span class="m">z<sub>j+1</sub>=max{{k−1, 1+G(z<sub>j</sub>)}}−s(j)</span> (cap-z; <span class="m">z<sub>j</sub>&lt;0</span>이면 둘째 항 생략, 마지막 빼고 <span class="m">j</span>로 자름)를 돌리면 <code>cap</code>이 32,767 / 65,535 (<span class="m">≤3M/4</span>)를 준다.</p>

<div class="fig">
  {svg_cap_k16()}
  <div class="cap"><b>그림 10.</b> 실제 계산된 보조정리 5 기저 k = 16 (M = 65,536) 상계 곡선 z<sub>j</sub>.</div>
</div>

<p class="clearfix"><strong>귀납 (k ≥ 18):</strong> <span class="m">D=P+M/2</span>. 구간 <span class="m">[P+M/4, D]</span>는 길이 <span class="m">2<sup>k−2</sup></span>, 접두 <span class="m">4n+1</span>(여전히 홀수, <code>00</code> 없음). 귀납 가정으로 <span class="m">v<sub>D</sub>≤D−M/16</span>. <span class="m">[P,D)</span>에서 증가 <span class="m">≤ k+1</span>, <span class="m">P</span> 아래 진입 <span class="m">≤ P+k &lt; D</span>라 최초 <span class="m">v<sub>D+j</sub>≥D</span>는 <span class="m">j≥M/(16(k+1))</span>이고 재진입 초과 <span class="m">≤ k+1</span>. <span class="m">p=⌈log(k+2)⌉</span>에서 <span class="m">j</span> 최상위 비트는 최소 <span class="m">k−4−⌈log(k+1)⌉</span>: <span class="m">18≤k≤30 (p=5)</span> 최소 9, <span class="m">k≥31, p≤15</span> 최소 22, <span class="m">p≥16</span> 최소 <span class="m">2<sup>p−1</sup>−p−5 ≥ 6p+3</span>. 늦은 진입 비교로 초과량 <span class="m">≤ 2<sup>3p</sup> ≤ M/4</span>가 유지된다. 마지막에 <span class="m">P=M=B/2 (n=1)</span> 대입으로 <span class="m">v<sub>B</sub> ≤ 7B/8</span>. <span class="qed">□</span></p>

<h2><span class="num">3</span> 부호 점화식의 하강 (명제 7)</h2>
<p><span class="m">K=2<sup>k</sup>, U=2<sup>K/2</sup>, e∈{{0,1}}</span>에 대해 <span class="m">t=U, U−1, …, 1</span> 순으로</p>
<div class="eq">
  <div class="eq-body">y′ = F(y) − s(t−1) &nbsp;(y ≥ 0), &nbsp;&nbsp;&nbsp;&nbsp; y′ = y + K − s(−1−y) − s(t−1+e) &nbsp;(y &lt; 0)</div>
  <span class="tag">(signed)</span>
</div>
<p>를 적용한다. <span class="m">P<sub>e</sub>(K)</span>는 <span class="m">[−(8K)<sup>10</sup>, 20K]</span>의 모든 시작값이 같은 끝값을 갖는다는 명제다.</p>

<div class="lemma-box coral">
  <div class="lhead"><span>명제 7 · 부호 점화식 하강</span><span>K<sub>0</sub>=1024, K<sub>r+1</sub>=2<sup>K<sub>r</sub>+1</sup></span></div>
  <div class="lbody"><span class="m">P<sub>0</sub>(K<sub>0</sub>)</span>가 성립하고, 모든 <span class="m">r ≥ 0</span>에 대해 <span class="m">P<sub>0</sub>(K<sub>r</sub>) ⇒ P<sub>0</sub>(K<sub>r+1</sub>) ∧ P<sub>1</sub>(K<sub>r+1</sub>)</span>이다.</div>
</div>

<div class="fig">
  {svg_descent_timeline()}
  <div class="cap"><b>그림 11.</b> 명제 7의 전체 시각 흐름. t=K 이후 z=y−K로 이동하면 e가 증발하고, 절반 구간이 정확히 P₀(K<sub>r</sub>)가 된다.</div>
</div>

<div class="proof-head">증명</div>
<p><strong>1단계 (초기 축소).</strong> 앞 <span class="m">2<sup>⌊K/8⌋</sup></span>걸음에서 <span class="m">s(t−1)≥3K/8, s(t−1+e)≤K/2</span>. 초기 범위의 상태 자릿수 합 <span class="m">≤ 10(3+k) &lt; K/4</span> (<span class="m">K=1024: 130&lt;256</span>). 따라서 <span class="m">y≥K</span>는 <span class="m">K/8</span> 이상 감소, <span class="m">y&lt;0</span>은 <span class="m">K/4</span> 이상 증가해 <span class="m">161 + 4(8K)<sup>10</sup>/K &lt; 2<sup>⌊K/8⌋</sup></span>걸음(<span class="m">K=1024</span>에서 비율 0.0156, 두 배마다 주항 512배 vs 우변 <span class="m">2<sup>K/8</sup></span>배) 안에 <span class="m">[−K/2, K)</span>에 진입한다. 이후 음수 출력 <span class="m">≤ K−1</span>, 양수 출력 <span class="m">≥ −K/2</span>가 영구 유지된다. <span class="m">0≤z=y−K&lt;K</span>인 동안 <span class="m">z′=F(z)+1−s(t−1)</span> (zplus), 진입 초과 <span class="m">≤ k−1</span>.</p>
<ul>
  <li><strong>기저 (K=1024, e=0):</strong> <span class="m">y≥0</span> 자체를 바닥 1025, 계수 1 역순 과정과 비교(음수 진입 <span class="m">≤1023</span>) → 표로 <span class="m">y≤1844&lt;8K</span>. <span class="m">t=32K=32768</span>에 <span class="m">[−4K,8K]</span> 진입, <code>base</code>가 <span class="m">t=32768…22755</span> 후 <code>{{962}}</code>를 준다.</li>
  <li><strong>귀납 (k ≥ 1025):</strong> 보조정리 6으로 (zplus)가 <span class="m">z ≤ 1.8k &lt; K</span>를 유지한다.</li>
</ul>

<p><strong>2단계 (두 연속 구간, k ≥ 1025).</strong> <span class="m">t≤4K</span>에서 <span class="m">s(t−1)≤k+2</span>이므로 <span class="m">t≤3K</span> 내내 <span class="m">−k−2 ≤ y ≤ K+1.8k</span>. <span class="m">t=3K−n</span> 및 <span class="m">t=2K−n</span> (<span class="m">0≤n&lt;K</span>) 모두 <span class="m">s(t−1)=1+k−s(n)</span>이므로 <span class="m">v=K−1−y</span>에 대해:</p>
<div class="eq">
  <div class="eq-body" style="text-align:left; font-size:8.9pt;">
    (inner) <span class="m">0≤v&lt;K: v′=F(v)+1−s(n)</span> &nbsp;|&nbsp;
    (reset) <span class="m">y&lt;0: v′=F(−1−y)+s(t−1+e)∈[0,4k]</span> &nbsp;|&nbsp;
    (above) <span class="m">y=K+z: z′=F(z)−k+s(n)</span> (재진입 <span class="m">v′≤k</span>)
  </div>
  <span class="tag">구간 3식</span>
</div>
<p>끝 걸음(<span class="m">n=K−1</span>)은 <span class="m">s(t−1)=1</span>이라 출력이 <span class="m">y≥−1</span>. <span class="m">p=⌈log(4k)⌉, H=2<sup>p</sup>, J=K/(8(k+1))</span>로 두면 <span class="m">n≥J</span>에서 <span class="m">⌊log n⌋≥k−⌈log(8(k+1))⌉≥6p+3</span> (<span class="m">k=1025: 1011≥81</span>), <span class="m">H³&lt;K</span>라 늦은 진입 <span class="m">[0,4k]</span>가 끝까지 <span class="m">v≤H³&lt;K</span>.</p>
<ul>
  <li><strong>첫 구간 끝(t=2K):</strong> <span class="m">[K/2,K]</span> 내내 갇히면 보조정리 5로 <span class="m">v<sub>K</sub>≤7K/8</span>; 재진입하면 마지막 재진입(<span class="m">≥K/2&gt;J</span>)에 늦은 진입으로 <span class="m">v<sub>K</sub>≤H³&lt;7K/8</span>; 밖이면 <span class="m">y=−1</span> 또는 <span class="m">0≤y−K≤1.8k</span>.</li>
  <li><strong>둘째 구간(t=2K−n):</strong> <span class="m">0≤v≤7K/8</span>이면 보조정리 4(<span class="m">a=0</span>)로 <span class="m">n≥J</span>에 탈출. <span class="m">y=−1</span>은 <span class="m">v<sub>1</sub>=s(2K−1+e)∈{{1,k+1}}</span>; <span class="m">0≤y−K≤1.8k</span>는 <span class="m">1.8k+2⌈log(2k)⌉+1&lt;2k</span>라 2걸음 안에 <span class="m">0≤v≤k</span>. 뒤 둘은 <span class="m">v<sub>i</sub>≥i</span>면 보조정리 4, 아니면 <code>early</code> 21건(<span class="m">t&lt;56</span>이면 보조정리 4; <span class="m">t&lt;109, −6≤v<sub>t</sub>&lt;0</span>이면 다음 걸음 <span class="m">v<sub>t+1</sub>=k−1−s(t)−F(z)≥k−15&gt;t+17</span>라 다시 보조정리 4). 어느 경우든 탈출은 <span class="m">J</span> 이후다. 따라서 <span class="m">t=K</span>에서 <span class="m">y=−1</span> 또는 <span class="m">−1−H³ ≤ y−K ≤ 1.8k</span> (near).</li>
</ul>

<p class="clearfix"><strong>3단계 (정확한 하강).</strong> <span class="m">t=K−n</span> (<span class="m">0≤n&lt;K</span>), <span class="m">z=y−K</span>. <span class="m">n=0</span>의 <span class="m">y=−1</span>은 <span class="m">z′=−1−s(K−1+e)∈{{−1−k,−2}}</span>로 즉시 진입. 나머지 <span class="m">0≤y&lt;2K</span>는 <strong><span class="m">e</span>가 사라진</strong> 식 <span class="m">z′=F(z)+1−s(t−1)</span> (<span class="m">z≥0</span>), <span class="m">z+k−s(−1−z)−s(t−1)</span> (<span class="m">z&lt;0</span>)이다. 음수 쪽 <span class="m">w=−1−z</span>는 <span class="m">w′=F(w)−s(n)</span>(진입 <span class="m">≤k&lt;H³</span>)라 보조정리 3으로 <span class="m">w≤H⁹</span>; 양수 쪽 진입 <span class="m">≤k−1&lt;2k</span>라 보조정리 6으로 <span class="m">z≤12k</span>. <span class="m">1+H⁹&lt;K</span>, <span class="m">12k&lt;K</span>라 <span class="m">0≤y&lt;2K</span>가 끝까지 유지된다. <span class="m">D=k−1=K<sub>r</sub></span>로 두고 <span class="m">t=K/2+u</span> (<span class="m">u=2<sup>D/2</sup>,…,1</span>)를 자르면 <span class="m">s(t−1)=1+s(u−1)</span>이라 정확히 매개변수 <span class="m">D, e=0</span>의 (signed)다. <span class="m">H&lt;8k=8(D+1), D≥1024</span>에서 <span class="m">(1+1/D)⁹&lt;2&lt;8D ⇒ 1+H⁹≤(8D)<sup>10</sup></span>, <span class="m">12k≤20D</span>. <span class="m">P<sub>0</sub>(D)</span>로 <span class="m">t=K/2+1</span> 직후 모두 같아지고 남은 갱신은 공통이므로 <span class="m">P<sub>0</sub>(K<sub>r+1</sub>)∧P<sub>1</sub>(K<sub>r+1</sub>)</span>. <span class="qed">□</span></p>

<h2><span class="num">4</span> 원 궤도 임베딩과 주정리 (정리 1)</h2>
<div class="lemma-box">
  <div class="lhead"><span>정리 1 · A096303 주정리</span><span>OEIS A096303</span></div>
  <div class="lbody">모든 <span class="m">x ≥ 1</span>에 대해 <span class="m">F<sup>i</sup>(x) = F<sup>j</sup>(1)</span>인 <span class="m">i, j ≥ 0</span>이 존재한다.</div>
</div>

<div class="fig">
  {svg_three_blocks()}
  <div class="cap"><b>그림 12.</b> 원 궤도의 세 블록 (c, c, c+1) 임베딩 흐름도.</div>
</div>

<div class="proof-head">증명</div>
<p><span class="m">r ≥ 1</span>을 잡고 <span class="m">h=K<sub>r</sub>=2<sup>k</sup></span> (<span class="m">k=K<sub>r−1</sub>+1≥1025</span>), <span class="m">A=2<sup>h</sup>, c=A−h−1, a=2<sup>c−1</sup>−1, N=(4a+1)A²</span>로 둔다. <span class="m">N</span> 아래에서 <span class="m">s(x)≤c+1+2h≤2c</span>이므로 <span class="m">[1,N]</span>의 모든 궤도는 <span class="m">[N,N+2c]</span>로 진입한다. 세 연속 길이-<span class="m">A²</span> 블록의 접두 <span class="m">4a+1, 4a+2, 4a+3</span>의 합은 각각 <span class="m">c, c, c+1</span>이며 경계 걸음은 항상 <strong>입력 위치</strong> 블록 규칙으로 계산한다.</p>

<p><strong>앞 두 블록 공통 규칙과 상계.</strong> 상대 위치 <span class="m">qA+y</span>에 <span class="m">T<sub>c</sub></span>를 쓰고 <span class="m">(q+1)A</span>를 빼면:</p>
<div class="eq">
  <div class="eq-body" style="text-align:left; font-size:8.9pt;">
    (row+) &nbsp; <span class="m">0≤y&lt;A: y′ = F(y)+s(q)−h−1, &nbsp; v = A−1−y, &nbsp; i = q</span><br/>
    (row−) &nbsp; <span class="m">−A≤y&lt;0: y′ = y+s(q−1)−1−s(−1−y), &nbsp; v = −1−y, &nbsp; i = q−1</span>
  </div>
  <span class="tag">행 규칙</span>
</div>
<p>둘 다 <span class="m">v</span>가 (★)를 따른다. 음수 가지에서 <span class="m">v′≥A</span> (<span class="m">0≤v′−A≤h</span>)이면 <span class="m">(q+1)A−1−v′ = qA−1−(v′−A)</span>로 <strong>재표기</strong>한다(물리 걸음 1회 소비, 행 인덱스 <span class="m">q</span> 유지, 시계 <span class="m">q−1</span>). 양수 복귀 후 <span class="m">y′=F(y)−1−s(A−1−q)</span>라 보조정리 6으로 행 <span class="m">A</span>까지 <span class="m">y≤h+1.8k</span>. 음수 진입은 <span class="m">v≤h</span>이고 <span class="m">J=2<sup>6k+3</sup></span> 이후는 늦은 진입으로 <span class="m">v≤h³</span>(<span class="m">i=A−1</span>에서 한 걸음 전 복귀 <span class="m">v<sub>A−1</sub>≤h</span>). 재표기는 <span class="m">q≥(A−h)/(h+1)&gt;J+1</span>이 필요해 블록당 최대 1회이며 직후 항상 늦은 시계다.</p>

<ul>
  <li><strong>첫 블록:</strong> 진입 <span class="m">x∈[0,2c]</span>는 행 0 또는 행 1(<span class="m">v≥2h+1</span>). 보조정리 4로 행 <span class="m">A</span>까지 음수 진입. <span class="m">y<sub>A</sub>≥0</span>이면 2블록 행 0의 <span class="m">y≤h+1.8k</span>. <span class="m">y<sub>A</sub>&lt;0</span>이면 (row−) 1회 더 계산: <span class="m">v<sub>A</sub>≥A</span>면 <span class="m">s(A−1)=h</span>라 <span class="m">v<sub>A</sub>=A</span>뿐이고 재표기(<span class="m">y=−1</span>) 후 <span class="m">v<sub>A</sub>=1−h</span>(2블록 행 1, <span class="m">y=h−2</span>); <span class="m">v<sub>A</sub>&lt;0</span>이면 2블록 행 1의 <span class="m">0≤y≤h</span>; <span class="m">0≤v<sub>A</sub>&lt;A</span>면 늦은 진입(<span class="m">v<sub>A</sub>≤h³</span>) 또는 보조정리 5(<span class="m">v<sub>A</sub>≤7A/8</span>)로 2블록 행 0의 <span class="m">y∈[A/8−1, A)</span>.</li>
  <li><strong>둘째 블록:</strong> 큰 시작(<span class="m">≥A/8−1</span>)은 보조정리 4로 <span class="m">i≥J</span>에서 음수 진입. 작은 시작(행 0의 <span class="m">≤h+1.8k</span> 또는 행 1의 <span class="m">≤h</span>)은 <span class="m">s(y)≤k+1</span>이라 늦어도 행 3(<span class="m">i≤2</span>)에서 <span class="m">0≤v<sub>i</sub>≤h</span>인 음수가 되고, 보조정리 4 또는 <code>early</code>(+<span class="m">v<sub>t+1</sub>=h−F(y)−s(t+1)≥t+17</span>)로 재표기가 강제된다. 따라서 모든 궤도가 각자의 시각에 띠 <strong><span class="m">N+2A²+y<sub>0</sub>, −h−1 ≤ y<sub>0</sub> ≤ h+1.8k</span></strong> (band)를 방문한다.</li>
  <li class="clearfix"><strong>셋째 블록:</strong> <span class="m">j=0</span>에서 <span class="m">y<sub>0</sub>≥0</span>이면 <span class="m">y<sub>1</sub>=F(y<sub>0</sub>)−h</span>, <span class="m">y<sub>0</sub>&lt;0</span>이면 둘째 블록 (row−)로 <span class="m">y<sub>1</sub>=y<sub>0</sub>+h−1−s(−1−y<sub>0</sub>)</span>; 모두 <span class="m">−2h≤y<sub>1</sub>≤h</span>. <span class="m">1≤j&lt;A</span>에서 <span class="m">t=A−j</span>로 두면 <span class="m">s(j)=h−s(t−1), s(j−1)=h−s(t)</span>라 3블록(<span class="m">T<sub>c+1</sub></span>) 규칙이 <strong>정확히 <span class="m">K=h, e=1</span>인 (signed)</strong>다. <span class="m">y<sub>j</sub>−h≤1.8k</span>(보조정리 6), <span class="m">w=−1−y<sub>j</sub>≤(2h)³</span>(보조정리 3)라 끝까지 <span class="m">−A&lt;y<sub>j</sub>&lt;A</span>. <span class="m">t=2<sup>h/2</sup></span> 갱신 직전부터 명제 7의 <span class="m">P<sub>1</sub>(h)</span>를 적용하면 모든 궤도가 같은 물리점 <span class="m">N+3A²+y<sub>A</sub></span>를 방문한다. <span class="m">r→∞</span>이면 <span class="m">N→∞</span>이므로 임의의 <span class="m">1, x</span>가 합류한다. <span class="qed">□</span></li>
</ul>

<h2><span class="num">5</span> 정량적 상계 (명제 8)</h2>
<div class="lemma-box sage">
  <div class="lhead"><span>명제 8 · 고정 드리프트 b의 합류 위치 상계</span><span>Quantitative Bound</span></div>
  <div class="lbody">고정 정수 <span class="m">b ≥ 0</span>에 대해 충분히 큰 모든 <span class="m">X</span>마다, <span class="m">[1, X]</span>의 모든 <span class="m">T<sub>b</sub></span>-궤도가 공유하는 점 <span class="m">J<sub>X</sub></span>가 존재하며 <span class="m">X ≤ J<sub>X</sub> ≤ X + O<sub>b</sub>(X log log X / √log X)</span>.</div>
</div>

<div class="fig">
  {svg_prop8_ruler()}
  <div class="cap"><b>그림 13.</b> 명제 8의 비트 비중첩 배치와 4단계 초과량 연쇄 상계.</div>
</div>

<p class="clearfix"><span class="proof-head">증명</span> &nbsp; <span class="m">M=⌈log X⌉</span>로 두고 <span class="m">4A≤M</span> (<span class="m">A=2<sup>h</sup></span>)인 최대 허용 <span class="m">h=K<sub>r</sub></span> (<span class="m">r≥1</span>)을 잡는다. 다음 탑 값이 <span class="m">2A</span>라 <span class="m">M&lt;4·2<sup>2A</sup></span>. <span class="m">c=A−h−1, p=c−b−3, L=M−p, P=⌈X/2<sup>L</sup>⌉, Y=P2<sup>L</sup>, d=b+s(P)</span>로 두면 큰 <span class="m">X</span>에서 <span class="m">p≥1, 1≤P≤2<sup>p</sup>, d≤c−3</span>. 이제 <span class="m">E=2A+3, D=A+2h, w=c−d−3≥0</span>, <span class="m">N′=Y+2<sup>E</sup>+2<sup>D</sup>+(4(2<sup>w</sup>−1)+1)A²</span>로 잡으면 <span class="m">L&gt;E&gt;D&gt;2h+2+w</span>라 비트가 겹치지 않고 마지막 세 길이-<span class="m">A²</span> 블록의 접두 합(드리프트 <span class="m">b</span> 포함)은 <span class="m">d+2+(w+1,w+1,w+2)=(c,c,c+1)</span>(<span class="m">w=0</span> 포함)이다. 경계별 초과량은 <span class="m">Y: M+b&lt;2<sup>E</sup></span>, <span class="m">Y+2<sup>E</sup>: d+E&lt;2<sup>D</sup></span>, <span class="m">Y+2<sup>E</sup>+2<sup>D</sup>: d+1+D&lt;A²</span>, <span class="m">N′: d+2+(2h+2+w)=c+2h+1≤2c</span>. 4절 증명이 그대로 적용되어 공통점 <span class="m">J<sub>X</sub>&lt;N′+4A²</span>이며, <span class="m">(2<sup>w+2</sup>+1)A²&lt;2<sup>D</sup></span>라 <span class="m">N′+4A²&lt;Y+2<sup>L</sup></span>. 따라서 <span class="m">Y&lt;X+2<sup>L</sup></span>에서 <span class="m">0 ≤ J<sub>X</sub>−X &lt; 2<sup>L+1</sup> ≤ 4X·2<sup>−p</sup></span>, <span class="m">2<sup>−p</sup>=2<sup>b+4</sup>A2<sup>−A</sup></span>. <span class="m">A&gt;(log M−2)/2</span>와 <span class="m">a2<sup>−a</sup></span> 단조 감소(<span class="m">a≥2</span>)로부터 <span class="m">O<sub>b</sub>(X log log X / √log X)</span>를 얻는다. <span class="qed">□</span></p>

<div class="callout sage" style="margin-top:10px;">
  <span class="ctitle">검증 요약:</span>
  이 노트의 모든 데이터 그래프(그림 2, 3, 5, 7, 10)는 Python에서 정확한 <span class="m">s(x), F(x), G(x)</span>로 직접 계산해 SVG로 삽입했다.
  <code>drlake/</code> Lean 형식화가 완료되면 중복과 우회 증명을 덜어낸 가독화 Lean 4 버전(<strong>Digest 1</strong>)이 이어질 예정이다.
</div>

</body>
</html>
"""

# ---------------------------------------------------------------------------
# Render via headless Chrome
# ---------------------------------------------------------------------------
def render_pdf(html_path: Path, pdf_path: Path) -> None:
    uri = html_path.resolve().as_uri()
    cmd = [
        str(CHROME),
        "--headless=new",
        "--disable-gpu",
        "--no-pdf-header-footer",
        f"--print-to-pdf={pdf_path}",
        uri,
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if res.returncode != 0 or not pdf_path.exists():
        raise RuntimeError(f"Chrome failed ({res.returncode}): {res.stderr}")
    print(f"OK  {pdf_path.name}  ({pdf_path.stat().st_size:,} bytes)")


def main() -> None:
    d2_html = BUILD / "digest2_summary.html"
    d3_html = BUILD / "digest3_proof.html"
    d2_html.write_text(build_digest2_html(), encoding="utf-8")
    d3_html.write_text(build_digest3_html(), encoding="utf-8")
    render_pdf(d2_html, ROOT / "digest2_summary.pdf")
    render_pdf(d3_html, ROOT / "digest3_proof.pdf")


if __name__ == "__main__":
    main()
