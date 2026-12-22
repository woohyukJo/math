# A delay forced by the digits of the last passage time

Fix an integer $b\ge5$ and a weight $0<r<1$. Let $s$ be the base-$b$ digit sum, put $L=1+r+\cdots+r^{b-1}$, and suppose
$$
 r^2L\ge1,\qquad r^3+\cdots+r^{b-1}\ge r . \tag{1}
$$
These inequalities hold at $b=6$, $r=4/5$. The lemma below strengthens a strict weighted inequality to a definite delay. It is the reason the large spatial cell and the longer clock word in the first version of [SixWindows](../../../base06/notes/SixWindows.md) can be removed.

## 1. Digit mass

Write $S(x)=s(b^n x)$ when $x\ge0$ has a finite expansion and $b^n x$ is an integer. Define an increasing function $M$ on $[0,\infty)$ by $M(0)=0$ and
$$
 M((d+1)b^{-n})-M(db^{-n})=L^{-n}r^{s(d)}
 \qquad (d,n\ge0\text{ integers}). \tag{2}
$$
The subdivisions are consistent since the $b$ factors for the next digit sum to $L$. The mass of an interval of length at most $b^{-n}$ is at most $2L^{-n}$. Thus (2) extends uniquely to a continuous function, strictly increasing since every open interval contains a whole elementary interval. In particular $M(1)=1$, $M(bx)=LM(x)$ and
$$
 M(d/b+u)-M(d/b)=r^d M(u)\qquad(0\le d<b,\ 0\le u\le 1/b)
$$
for integral $d$. This last identity follows by subdivision inside the given cell. Similarly $M(1+u)-1=rM(u)$ for $0\le u\le1$.

## 2. The lemma

Let $H:[0,1)\to[0,\infty)$ be increasing. Suppose some $\kappa>1$ gives
$$
 M(H(y))-M(H(x))\ge\kappa\big(M(y)-M(x)\big)\qquad(0\le x<y<1). \tag{3}
$$
Suppose further that for every $x$ with a finite expansion, $H(x)$ has a finite expansion and
$$
 S(H(x))\le S(x)+1 . \tag{4}
$$
Then
$$
 H(b^{-n})\ge 2b^{-n}\quad(n\ge1),\qquad
 H(2/b)\ge1,\qquad
 \sup_{x<1}H(x)>1+2/b . \tag{5}
$$

**Proof.** The difference $D(x)=M(H(x))-M(x)$ is strictly increasing by (3) and $D(0)\ge0$. In particular $H(x)>x$ for every $x>0$.

At a power $z=b^{-n}$ the ratio $H(z)/z$ has digit sum at most 2. If it is less than 2 it must be $1+\delta$, with $\delta=b^{-j}$ for some $j\ge1$. The possible $j$ are bounded since $M(1+\delta)\ge\kappa$ by (3) and scaling. If any such ratio occurs, take its **least** possible value and rescale by putting $h(x)=H(zx)/z$ for $0\le x\le1$. Then $h(1)=1+\delta$, $h(1/b)\ge(1+\delta)/b$, and (3)–(4) still hold on this closed interval. Write $d(x)=M(h(x))-M(x)$, so
$$
 d(1)=rM(\delta),\qquad d(1/b)\ge r M(\delta/b).
$$

Since $d$ strictly increases and $r^2<r$, we must have $h(2/b)>2/b+\delta/b$. But $S(h(2/b))\le3$. If $h(2/b)$ is below $3/b$, it can exceed $2/b$ by just a single power in the fractional places after the first. Thus $h(2/b)\ge2/b+\delta$ in all cases, including $\delta=1/b$.

For $\delta\le b^{-2}$, we now have $d(2/b)\ge r^2 M(\delta)$. As before $h(3/b)>3/b+\delta$ and its digit budget of 4 implies $h(3/b)\ge 3/b+b\delta$. Hence
$$
 d(3/b)\ge r^3 M(b\delta)=r^3 L M(\delta)\ge d(1),
$$
a contradiction. When $\delta=1/b$ we have $h(2/b)\ge3/b$, so $d(2/b)\ge r^2/L$ and $h(3/b)>4/b$. No point strictly between $4/b$ and 1 has digit sum at most 4. It follows that $h(3/b)\ge1$. Consequently $d(3/b)\ge(r^3+\cdots+r^{b-1})/L\ge d(1)$, again a contradiction.

This proves the bound at all powers in (5). In particular $H(1/b)\ge2/b$, so $D(1/b)\ge r/L$. We obtain $H(2/b)>3/b$ and thus $H(2/b)\ge1$ by its digit budget of 3. Finally $D(2/b)\ge (r^2+\cdots+r^{b-1})/L$. Taking a later fixed point of the domain and then a limit to 1 gives
$$
 \sup_{x<1}M(H(x))>1+\frac{r^2+\cdots+r^{b-1}}L
 \ \ge\ 1+\frac{r+r^2}L=M(1+2/b).
$$
This proves (5). $\square$

For the application, $H$ is the last passage time multiplied by $b$. A bound on the total mass from the origin would not be sufficient here. The essential input is (3) on **each** intervening interval.
