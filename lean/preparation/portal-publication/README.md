# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Improving Cope’s binary-outcome local model for five and six inputs

## Original statement

    Let Alice have five inputs and Bob six, with two successful outcomes per party. Construct a local hidden-variable simulation at a single common detection efficiency $\eta$ with $\frac{3}{7}<\eta\le 1$. For every binary no-signalling table $p$, the simulation must reproduce the full independently lossy table $p_\eta$, including failures. Its mixture weights may depend on $p$, but are shared across all input pairs. The baseline $\frac{3}{7}$ is the bound obtained from Cope’s two-input guessing strategy in this scenario.

## Source or original work

    Thomas Cope, The Binary-Outcome Detection Loophole, New Journal of Physics, volume 23, article 073032, 2021. DOI 10.1088/1367-2630/ac10a5. Printed page seven, second paragraph of Conclusions and Discussion, proposes improving the asymmetric strategy and singles out five and six inputs. Printed pages five and six give the bound and discuss the strategy families tested.

## Definitions and assumptions

    Let $X=\{0,1,2,3,4\}$, $Y=\{0,1,2,3,4,5\}$, and $a,b\in\{0,1\}$. All entries of $p$ are nonnegative and satisfy $\sum_{a,b}p(a,b\mid x,y)=1$ for every $x\in X$ and $y\in Y$. No-signalling means $\sum_{b}p(a,b\mid x,y)=\sum_b p(a,b\mid x,y')$ for every $x,y,y',a$ and $\sum_{a}p(a,b\mid x,y)=\sum_a p(a,b\mid x',y)$ for every $x,x',y,b$. Write these marginals as $p_A(a\mid x)$ and $p_B(b\mid y)$.
    
    Introduce a distinct failure outcome $F$ for each party and set $O=\{0,1,F\}$. The equal-efficiency failures are independent, so for every input pair and every pair of successful outcomes the full table is defined by
    $$
    \begin{aligned}
    p_\eta(a,b\mid x,y)&=\eta^2p(a,b\mid x,y),\\
    p_\eta(a,F\mid x,y)&=\eta(1-\eta)p_A(a\mid x),\\
    p_\eta(F,b\mid x,y)&=\eta(1-\eta)p_B(b\mid y),\\
    p_\eta(F,F\mid x,y)&=(1-\eta)^2 .
    \end{aligned}
    $$
    
    Locality of $p_\eta$ means there are real weights $w_{f,g}\ge 0$ on all pairs of deterministic responses $f:X\to O$, $g:Y\to O$, with $\sum_{f,g}w_{f,g}=1$, such that the following holds for every $x\in X$, $y\in Y$, and $a',b'\in O$:
    $$
    p_\eta(a',b'\mid x,y)=
    \sum_{f:X\to O}\sum_{g:Y\to O} w_{f,g}\,\mathbf{1}_{\{f(x)=a',\,g(y)=b'\}}.
    $$
