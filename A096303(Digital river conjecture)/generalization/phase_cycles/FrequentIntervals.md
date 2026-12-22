# Frequent translated intervals at a fixed drift

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $T_d(x)=x+s(x)+d$. Two results below have different scales. In Section 1 the proportion of successful starts tends to one uniformly over all long intervals and all drifts. Section 2 allows longer perturbations and larger sets of inputs in return for a smaller lower bound on the number of placements.

## 1. Robust meetings for almost every start in every interval

Take any integer interval $I\subset[0,\infty)$ of length $L$, any $d\ge0$, and use $w,n$ of [UniformWindows](UniformWindows.md). Thus $n\asymp_b(\log\log L)^{1/7}$. Take nonnegative integers $t,H$ with
$$
 t\log(2n)+H=o(\sqrt n).
$$
From a start $x$ allow an initial change $u$ and errors $\epsilon_1,\ldots,\epsilon_t$, with
$$
 |u|+\sum_{i=1}^t|\epsilon_i|\le H,\qquad
 Z_0=x+u,\qquad Z_i=T_d(Z_{i-1})+\epsilon_i\quad(1\le i\le n).
$$
Use zero errors after $t$ and keep only paths with nonnegative inputs and outputs.

**Theorem.** For a proportion $1-o(1)$ of $x$ in $I$, simultaneously for all these paths the value of $Z_n$ identifies precisely the equal residues
$$
 2^t(x+u+d)+\sum_{i=1}^t2^{t-i}\epsilon_i\pmod m. \tag{1}
$$
In particular if $x_i=T_d^i(x)$, then for all $0\le i,j\le t$ and $|v|,|v'|\le H$ with nonnegative starts,
$$
 T_d^{n-i}(x_i+v)=T_d^{n-j}(x_j+v')
 \quad\Longleftrightarrow\quad
 2^{t-i}(x_i+v+d)\equiv2^{t-j}(x_j+v'+d)\pmod m. \tag{2}
$$
These are designated times. There may be other meetings after a different number of steps. The result holds simultaneously at $x$ plus any fixed number of prescribed nonnegative offsets, even if the offsets depend on $L$, by the union bound on translated intervals.

**Proof.** In the low-residue assertion of UniformWindows take $B=b^r$, $r=\lceil(9/4)\log_b n\rceil$ instead. All size and divisibility requirements still hold for large $L$. In the final Fourier estimate the character decay exponent has size at least $c_b n^{3/2}/\log(2n)$, dominating the $O_b(n\log w)$ loss. Thus the residue vector $(x_i\bmod B)_{0\le i<n}$ can again be coupled to independent uniforms with failure probability $o(1)$.

Put $W=H+tDr$ and $S=W+nDr$. Discard if any reference residue is within $S$ of an end of $[0,B)$, at total cost
$$
 o(1)+O(n(S+1)/B)=o(1).
$$
On the retained event, through time $t$ each perturbation changes the position relative to $x_i$ by at most $H+iDr$. Indeed the two positions remain in the same block of width $B$, so the difference between their digit sums is at most $Dr$. At time $t$ the full set therefore lies in $x_t+[-W,W]$.

Consider now **all** offsets $z\in[-W,W]$ at time $t$. Up to time $n$ their differences from the reference stay bounded by $S$ by the same induction. On the independent uniform residues $R_i$ define a process for each offset by
$$
 e_t=z,\qquad e_{i+1}=e_i+s((R_i+e_i)\bmod B)-s(R_i).
$$
It agrees with the actual difference on the retained event. The vector $((R_i+e_i)\bmod B)_{t\le i<n}$ is itself a vector of independent uniforms, since each shift depends only on previous uniforms. This assertion is made **before** conditioning on success of the coupling or on avoidance of the endpoints.

Compare each pair $z,z+m$ in the interval. Extend the shifted independent residues for $z$ by independent high digits as in the [finite-window coupling](LocalMeeting.md). On the retained event the signed carry process started at gap $m$ agrees at every step with the gap of this pair, since both positions remain in the reference block and thus no carry or borrow beyond $B$ is needed to compare them. By [CarryProcess](CarryProcess.md) its unconditional probability of failing to reach zero in $n-t$ steps is $O_b(1/\sqrt{n-t})$. The union over the at most $2W+1$ such pairs costs $o(1)$. The original discarded event is counted just once. Chaining consecutive pairs at distance $m$ merges every residue in the entire interval. Unlike residues cannot meet at the designated final time by invertibility of doubling modulo $m$. This proves (1), and (2) uses only one perturbation on each path. $\square$

For example $t=H=\lfloor n^{1/3}\rfloor$ works. The same argument with no errors beyond the initial position allows $H=o((\log\log L)^{1/14})$.

## 2. More time and larger perturbations on many translated sets

Fix $k\ge1$ and $0<\gamma<1/2$. Take $N$ sufficiently large and $k$ arbitrary integer offsets $0\le a_y\le b^{N^\gamma}$. Allow any given drift $0\le d\le b^{N^\gamma}$. Use $\eta$ of [SimultaneousIntervals](SimultaneousIntervals.md) for this $k$. We show that with
$$
 n\asymp_{b,k}(\log N)^\eta,\qquad t=\lfloor n/3\rfloor,\qquad H\asymp_{b,k}n\log n
$$
there are at least
$$
 b^N \exp\left(-O_{b,k,\gamma}\big((\log N)^{1/2+\eta}\log\log N\big)\right) \tag{3}
$$
distinct $0\le x<b^N$ having the following property. For each $y$, start at any point in
$$
 [x+a_y,\ x+a_y+\lfloor n/2\rfloor]
$$
and allow any errors through time $t$ with total absolute value at most $H$. The final positions at time $n$ coincide within this family exactly for the equal residues (1), with $x+u$ replaced by the chosen starting point. The same $x$ works for all $k$ families. In particular (2) holds along every one of their central orbits. We may prescribe $x+d\bmod D$.

The proportion in (3) is at least $N^{-o(1)}$. The estimate is a lower bound, with no assertion here that the larger neighborhoods occur with proportion tending to one.

**Central digit sums.** For a uniform integer $0\le U<b^p$ there are $c_b,c'_b>0$ such that
$$
 \Pr\{s(U)=j\}\ge c'_b/\sqrt p
 \quad\text{if}\quad |j-Dp/2|\le c_b\sqrt p \tag{4}
$$
for large $p$. Here is an elementary proof. The sum of $p$ independent uniform digits has symmetric unimodal mass function, by convolution with the uniform digit law. Indeed the successive difference of the new probabilities at $i+1$ and $i$ is the old difference of masses at $i+1$ and $i-D$, divided by $b$. Their distances to the old center put this difference in the required order on each side of the new center.

Write $Z=s(U)-Dp/2$. Then $\mathbb E Z^2=\sigma_b^2p$ with $\sigma_b^2>0$, and $\mathbb E Z^4=O_b(p^2)$ by independence and centering. Taking $c_b=\sigma_b/2$, the contribution to the second moment from $|Z|>c_b\sqrt p$ is at least $3\sigma_b^2p/4$. Cauchy-Schwarz gives a positive lower bound on its probability. By the second moment bound a fixed positive mass remains for $c_b\sqrt p<|Z|\le C_b\sqrt p$ with $C_b$ sufficiently large. One atom there has mass $\gg_b1/\sqrt p$, proving (4) by unimodality.

**Applying the drift count.** Put $l=\lceil 2N^\gamma\rceil$, $p=N-l$, and let $J$ be the interval of drift values $d+j$ for the central integers $j$ in (4). Write $L=|J|\asymp_b\sqrt N$, $M=\lfloor\log_b L\rfloor$, $n=\lfloor M^\eta\rfloor$ and $H=\lfloor D\eta n\log_b M\rfloor$.

Choose an integer suffix $z$ in the middle half of $[0,b^l)$. For a proportion $1-o(1)$ of these suffixes, none of the $k$ intervals
$$
 E_y=[z+a_y,\ z+a_y+\lfloor n/2\rfloor]
$$
crosses a block boundary of width $b^{\lceil2\log_b n\rceil}$. This follows by counting the last $\lfloor n/2\rfloor$ places of each block. Thus $\operatorname{diam}F(E_y)\le n/2+O_b(\log n)\le n$. Choose $2\gamma<\beta<1$. The size condition in SimultaneousIntervals holds since $l+O_b(1)<L^\beta$ for large $N$. Every local orbit under a drift in $J$ with the permitted errors stays in $[0,b^l)$. Indeed the initial distance to either endpoint exceeds $b^l/5$, and until a first exit the total displacement is at most $n(d+Dp+Dl)+H=o(b^l)$.

For each retained $z$, by Section 7 of that note at least
$$
 L\, b^{-O_{b,k,\beta}(M^{1/2+\eta}\log(2M))}
$$
values $d+j\in J$ give the claimed property. Prescribe $z+d+j$ modulo $D$ as desired. Each such $j$ occurs for at least $c'_b b^p/\sqrt p$ prefixes $U$ by (4). At $x=U b^l+z$ the actual drift is $d$ and the suffix follows the recurrence with drift $d+j$, also with errors. Indeed $s(U)=j$ and no trajectory leaves its block. The shifted residues agree since $U b^l\equiv j\bmod D$. Distinct prefix and suffix choices give distinct $x$. Multiplying the counts proves (3). $\square$

The bounds concern starting positions. Even an exceptional set of zero upper Banach density could contain an entire prescribed orbit. Neither density result alone excludes two nonmeeting representatives of one label.
