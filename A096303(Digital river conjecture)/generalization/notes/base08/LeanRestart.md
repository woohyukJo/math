# A restart from the first sixty-fourth of an octal word

The [restart theorem](../../classification/lean/Classification/OctalRestart.lean) discharges Relaunch in [LeanGate](LeanGate.md). It works for both cycles. The induction starts at a 4096-word. Only clocks through 545 are tested directly before invoking the aligned lower theorem.

## 1. Shifted heights

Write $P=8^{m+2}$, $U=P/8$, $R=P/64=8^m$ and $s=s_8$. Let $a=1$ or 2. Write $X=P+w$ for a signed height $w$. For any nonnegative integer $e$ put $d=e$ when $X<P$ and $d=0$ otherwise. Use the rule
$$
 X'+s(i+d)=X+s(X)+a+d.
$$
The comparison residue $X-i+a-1$ doubles. Require it in $(1,2,4)$ for $a=1$ and $(3,6,5)$ for $a=2$. For $e=0$ this is the ordinary comparison at coefficient $a$. For $e=1$ it gives the signed update at coefficient $a+1$ in the physical word, until the first tentative output of height at least $P$. See [OctalWin](../../classification/lean/Classification/OctalWin.lean).

**Theorem.** For $m\ge2$, any eligible start $X\ge P$ at clock $i\le R$ reaches $2P$ or more by clock $P$, remaining nonnegative. In particular the reset after an early repeat in the penultimate block forces another repeat.

## 2. Approach to clock R

Use the reverse ceilings of [LeanAscent](LeanAscent.md) and [LeanSpeed](LeanSpeed.md). Since $s(i+d)\le s(i)+d$, the shifted update is bounded below by $F(X)+a-s(i)$ where $F(X)=X+s(X)$. A fresh deficit $P-1-X'$ on the way to $R$ is at most $7m-3-s(R-1-i)$. A continuing deficit $r=P-1-X$ has next value at most $F(r)-14-a-s(R-1-i)$. Consequently the same reverse ceiling $V$ applies at clock $R$.

For $m=2$ the ceiling is 18 and $s(r)\le9$. At clock $R$ one step suffices to reach $P$. At the other orders, a nonnegative deficit through the first nine clocks after $R$ decreases by at least $7m-S$, where $S$ bounds its digit sum and $V<9(7m-S)$. It therefore suffices to start with $X=P+x$, $x\ge0$, at clock $R+t$ with $t\le9$ and with $t\le1$ if $m=2$. See [OctalRestartEarly](../../classification/lean/Classification/OctalRestartEarly.lean).

## 3. The base case

At $m=2$ start the ordinary comparison for $x$ at clock 64 or 65 with coefficient $a+1$. Stop as soon as $x\ge64\lceil i/64\rceil$. At this point [the aligned lower theorem](LeanWait.md) reaches $4096$ by clock $4096$. All larger inputs at the initial clock are included.

The [finite check](../../classification/lean/Classification/OctalRestartCheck.lean) rounds each lower bound up to the prescribed residue $z$ and takes the least $F$ at $z,z+7,\ldots,z+28$. While the test is active through clock 545, $z\le582$, so $s(z)\le28$. More distant inputs cannot improve the minimum. The test reaches the stopping condition through clock 545 in all twelve cases. The [soundness proof](../../classification/lean/Classification/OctalRestartBase.lean) takes over at the first qualifying height. An [independent script](verify_octal_restart.py) propagates the whole remaining set of starting values instead of a scalar lower bound.

## 4. The inductive step

Let $m\ge3$. Between clocks $R$ and $U$, the height $x=X-P$ has local coefficient $a$ at local time $i-R$ while nonnegative. Initially this time may be as late as 9. The first 64-step check can have a short negative exit. If the output at local time $t$ is $-1-r$, the next excess is at least
$$
 7(m+2)+a-2-r-s(r)-s(t).
$$
This meets the recovery threshold in [LeanAscent](LeanAscent.md). The local check and the aligned continuation therefore reach $7R$ by time $U$. See [OctalRestartLocal](../../classification/lean/Classification/OctalRestartLocal.lean).

Hold $7R$ until clock $U$. In the reverse estimate the position uses $m$ digits and the clock uses $m+1$. A fall from $[7R,8R)$ gives the usual deficit bound since its position prefix has weight seven. A higher input cannot fall below $7R$ in one step. The continuing deficit has reverse coefficient $-a$. Thus at time $U$ it is at most $V$.

For $m\ge4$ the paired boundary estimate gives recovery of $7R$ by $U+9$. For $m=3$ a 64-step reverse word starting at 49 stays at most 49. It can be repeated at higher prefixes. From the ceiling 49 the first four post-boundary steps decrease a remaining deficit by at least $14,13,12,11$ respectively, whose sum exceeds 49. See [OctalRestartHold](../../classification/lean/Classification/OctalRestartHold.lean).

Above $7R$ use position prefix $7R$ and clock prefix $U$. The excess has coefficient $a+7\ge8$. By [LeanSpeed](LeanSpeed.md) it attains $R$ by local time $R/8$. For $m=3$ the time allowance is 64. Starting by local time 4, the scalar test reaches the line by time 26 and the same line argument applies. See [OctalRestartRun](../../classification/lean/Classification/OctalRestartRun.lean).

We now have $x\ge U$ at a clock $U+t$ with $t\le U/64$. The induction hypothesis at scale $U$ and $e=0$ applies to $x$ itself as the shifted height. Its ordinary coefficient is $a$ after the clock prefix is removed. Thus $2U$ is attained by time $2U$. The aligned comparison at coefficient $a+1$ finishes the passage to $P$. In every translation only inputs before the required hit need the digit identity.

The resulting theorem `GateBound.fromTwo` requires FirstTwo and GateDelay for each physical label. [LeanCell](LeanCell.md) subsequently discharges GateDelay. The separate delay condition at coefficient $a$ was discharged in [LeanDelay](LeanDelay.md).
