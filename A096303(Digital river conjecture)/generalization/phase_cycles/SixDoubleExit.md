# Coefficient three in the other two comparison phases

Write $s=s_6$ and $F(x)=x+s(x)$. We use both the clock shift of [SixExit](SixExit.md) and the position shift of [SixShiftExit](SixShiftExit.md).

**Lemma.** Let $P=6^h$, $h\ge2$. Under
$$
 x'=F(x)+3-s(i),\qquad x-i+2\equiv2^i p\pmod5,\quad p\in\{2,3\},
$$
any nonnegative start at clock 0, 1 or 2 reaches $P$ by clock $P$, with no earlier negative state.

**Proof.** A start at zero gets to clock 1 with a positive value if a step is needed. Put $j=i-1$ and $w=x+1$. The rule becomes
$$
 w'=F(w)+1-s(j)+5\nu_6(j+1)+5\nu_6(w),
 \qquad w-j\equiv 2^j(2p)\pmod5 .
$$
Here $2p\in\{1,4\}$, and $w\ge j$ initially, with equality excluded. We explain why each loss of this checkpoint is repaired before it can interfere with the last clock.

Use the notation of SixShiftExit at the first carry separating $j$ and $w$: its position is $l$, the next boundary $C$, the cost parameter $H=5l$ and the displacement $r=C-w$. Below the boundary the additional clock term only reduces the upper displacement bounds. For $l=1$ it prevents the sole possible loss $u=z=1$ of that note. For $2\le l\le7$ use its pre-boundary ceilings. Its table through the first nonpositive displacement is unchanged as an upper allowance since this return takes at most three steps, and $\nu_6(C+t+1)=0$ there. The possible lag $(t,w-C)=(2,1)$ follows $1,1,0$ and then recovers at the next step.

At $l\ge8$ use instead the bound of four steps to a nonpositive displacement proved for the clock addition in Section 2 of SixExit. The estimates in that proof are upper bounds for the displacement along a continuing lag. The added position term subtracts $5\nu_6(w)$ from each such update. Thus the same bounds hold by the increasing envelope used there. On the right at a first nonpositive displacement with local state $y=w-C$ and $0\le y<t\le4$, zero recovers immediately because of the position addition $H$. The only positive possibilities under the phase condition are $(2,1),(3,1),(4,3)$. The first two lead to zero. From $(4,3)$ the local values are $3,3,7$, the last a checkpoint because of the clock addition at $t=5$. This covers all losses and keeps $w\ge1$ as in the cited arguments.

If $w$ reaches $P$ at $j\le P-2$ but $x=P-1$, the next original step suffices since $s(i)\le5h=s(P-1)$. If still needed, at $j=P-1$ the checkpoint gives $w\ge P$. Equality would give gap 1 modulo 5 at an odd clock, whereas $2^j(2p)\in\{2,3\}$. Hence $x\ge P$ at this final input, which is $i=P$. $\square$
