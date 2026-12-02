import Verso
import VersoManual
import VersoBlueprint
import SpherePackingBlueprint.ToolchainWorkarounds
import SpherePackingBlueprint.Formalization
import SpherePackingBlueprint.Bibliography

open Verso.Genre
open Verso.Genre.Manual hiding citep citet citehere
open Informal

set_option doc.verso true
set_option linter.style.longLine false


#doc (Manual) "Cohn-Elkies Bounds" =>

:::group "ce_periodic"
Linear programming bound for periodic sphere packings.
:::

:::group "ce_general"
Passage from periodic to general packings.
:::

:::group "ce_optimal_function"
Existence of the optimal normalized auxiliary function in dimension eight.
:::

In 2003 Cohn and Elkies developed linear programming bounds that apply
directly to sphere packings; see {citet ElkiesCohn}[]. The goal of this
section is to formalize the Cohn-Elkies linear programming bound.

```tex
In 2003 Cohn and Elkies \cite{ElkiesCohn}  developed  linear programming bounds that apply directly to sphere packings. The goal of this section is to formalize the Cohn--Elkies linear programming bound.
```

The following theorem is the key result of {citet ElkiesCohn}[]. Note that the
original theorem is stated for a class of functions more general then Schwartz
functions.

```tex
The following theorem is the key result of \cite{ElkiesCohn}. (Note that the original theorem is stated for a class of functions more general then Schwartz functions.)
```

:::theorem "thm:Cohn-Elkies-periodic" (parent := "ce_periodic") (lean := "LinearProgrammingBound'") (uses := "SpherePacking.density, def:Fourier-Transform")
Let $`X\subset\mathbb{R}^d` be a discrete subset such that
$`\|x-y\|\geq 1` for any distinct $`x,y\in X`. Suppose that $`X` is
$`\Lambda`-periodic with respect to some lattice
$`\Lambda\subset\mathbb{R}^d`. Let $`f:\R^d\to\R` be a Schwartz function
that is not identically zero and satisfies
$`f(x)\leq 0` for $`\|x\|\geq 1` and
$`\widehat{f}(x)\geq0` for all $`x\in\R^d`.
Then the density of any $`\Lambda`-periodic sphere packing is bounded above by
$$`\frac{f(0)}{\widehat{f}(0)}\cdot \mathrm{vol}(B_d(0,1/2)).`
:::

```tex "thm:Cohn-Elkies-periodic"
\begin{theorem}[Cohn--Elkies {\cite{ElkiesCohn}}]\label{thm:Cohn-Elkies-periodic}\uses{def:Fourier-Transform, SpherePacking.density}\lean{LinearProgrammingBound'}\leanok

Let $X\subset\mathbb{R}^d$ be a discrete subset such that $\|x-y\|\geq 1$ for any distinct $x,y\in X$. Suppose that $X$ is $\Lambda$-periodic with respect to some lattice $\Lambda\subset\mathbb{R}^d$. Let $f:\R^d\to\R$ be a Schwartz function that is not identically zero and satisfies the following conditions:
\begin{equation}\label{eqn:Cohn-Elkies-condition-1}f(x)\leq 0\mbox{ for } \|x\|\geq 1\end{equation} and
\begin{equation}\label{eqn:Cohn-Elkies-condition-2}\widehat{f}(x)\geq0\mbox{ for all } x\in\R^d.\end{equation}
  Then the density of any $\Lambda$-periodic sphere packing is bounded above by $$\frac{f(0)}{\widehat{f}(0)}\cdot \mathrm{vol}(B_d(0,1/2)).$$
\end{theorem}
```

:::proof "thm:Cohn-Elkies-periodic" (uses := "thm:Poisson-summation-formula")
Here we reproduce the proof given in {citet ElkiesCohn}[].
The inequality
$$`\sharp (X/\Lambda)\cdot f(0)\geq \sum_{x\in X}\sum_{y\in X/\Lambda}f(x-y)=\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\sum_{\ell\in  \Lambda}f(x-y+l)`
follows from the first Cohn-Elkies condition of the theorem and the assumption
on the distances between points in $`X`.
/- -/
The equality
$$`\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\sum_{\ell\in  \Lambda}f(x-y+l)=\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\,e^{2\pi i m(x-y)}`
follows from the Poisson summation formula.
/- -/
The right-hand side of the above equation can be written as
$$`
\begin{aligned}
\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\,e^{2\pi i m(x-y)}\\
&=\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\cdot\big|\sum_{x\in X/\Lambda}e^{2\pi i m x}\big|^2.
\end{aligned}`
Note that $`\big|\sum_{x\in X/\Lambda}e^{2\pi i m x}\big|^2\geq0` for all
$`m\in\Lambda^*`. Moreover, the term corresponding to $`m=0` satisfies
$`\big|\sum_{x\in X/\Lambda}e^{2\pi i 0 x}\big|^2=\sharp (X/\Lambda)^2`.
/- -/
Now we use the second Cohn-Elkies condition and estimate
$$`\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\cdot\big|\sum_{x\in X/\Lambda}e^{2\pi i m(x-y)}\big|^2
\geq \frac{\sharp (X/\Lambda)^2}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\cdot \widehat{f}(0).`
Comparing inequalities, we arrive at
$$`\frac{\sharp (X/\Lambda)}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\leq \frac{f(0)}{\widehat{f}(0)}.`
Now we see that the density of the periodic packing $`\mathcal{P}_X` with balls
of radius $`1/2` is bounded by
$$`\Delta(\mathcal{P}_X)=\frac{\sharp (X/\Lambda)}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\cdot{\mathrm{vol}(B_d(0,1/2))}\leq
\frac{f(0)}{\widehat{f}(0)}\cdot \mathrm{vol}(B_d(0,1/2)).`
This finishes the proof of the theorem for periodic packings.
:::

```tex "thm:Cohn-Elkies-periodic" (slot := "proof")
\begin{proof}\uses{thm:Poisson-summation-formula}\leanok
Here we reproduce the proof given in \cite{ElkiesCohn}.

The inequality
\begin{equation}\label{eqn: sharp X 1}
\sharp (X/\Lambda)\cdot f(0)\geq \sum_{x\in X}\sum_{y\in X/\Lambda}f(x-y)=\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\sum_{\ell\in  \Lambda}f(x-y+l)\end{equation}
follows from the condition \eqref{eqn:Cohn-Elkies-condition-1} of the theorem and the assumption on the distances between points in $X$.
The equality
$$\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\sum_{\ell\in  \Lambda}f(x-y+l)=\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\,e^{2\pi i m(x-y)}.$$
follows from the Poisson summation formula.
The right hand side of the above equation can be written as
$$\sum_{x\in X/\Lambda}\sum_{y\in X/\Lambda}\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\,e^{2\pi i m(x-y)}=\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\cdot\big|\sum_{x\in X/\Lambda}e^{2\pi i m x}\big|^2.$$
Note that $\big|\sum_{x\in X/\Lambda}e^{2\pi i m x}\big|^2\geq0$ for all $m\in\Lambda^*$. Moreover,  the term corresponding to $m=0$ satisfies $\big|\sum_{x\in X/\Lambda}e^{2\pi i 0 x}\big|^2=\sharp (X/\Lambda)^2$.
Now we use the condition \eqref{eqn:Cohn-Elkies-condition-2} and estimate
\begin{equation}\label{eqn: sharp X 2}\frac{1}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\,\sum_{m\in \Lambda^*} \widehat{f}(m)\cdot\big|\sum_{x\in X/\Lambda}e^{2\pi i m(x-y)}\big|^2
\geq \frac{\sharp (X/\Lambda)^2}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\cdot \widehat{f}(0).
\end{equation}
Comparing inequalities \eqref{eqn: sharp X 1} and \eqref{eqn: sharp X 2} we arrive at
$$\frac{\sharp (X/\Lambda)}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\leq \frac{f(0)}{\widehat{f}(0)}.$$
Now we see that the density of the periodic packing $\mathcal{P}_X$ with balls of radius $1/2$ is bounded by
$$\Delta(\mathcal{P}_X)=\frac{\sharp (X/\Lambda)}{\mathrm{vol}(\mathbb{R}^d/\Lambda)}\cdot{\mathrm{vol}(B_d(0,1/2))}\leq
\frac{f(0)}{\widehat{f}(0)}\cdot \mathrm{vol}(B_d(0,1/2)).$$
This finishes the proof of the theorem for periodic packings.
\end{proof}
```

:::theorem "thm:Cohn-Elkies-general" (parent := "ce_general") (lean := "LinearProgrammingBound")
Let $`f:\R^d\to\R` be a Schwartz function that is not identically zero and
satisfies Cohn-Elkies condition 1 and Cohn-Elkies condition 2 above. Then the
density of any $`\Lambda`-periodic sphere packing is bounded above by
$$`\frac{f(0)}{\widehat{f}(0)}\cdot \mathrm{vol}(B_d(0,1/2)).`
:::

```tex "thm:Cohn-Elkies-general"
\begin{theorem}[Cohn--Elkies {\cite{ElkiesCohn}}]\label{thm:Cohn-Elkies-general}\lean{LinearProgrammingBound}\leanok
  Let $f:\R^d\to\R$ be a Schwartz function that is not identically zero and satisfies \eqref{eqn:Cohn-Elkies-condition-1} and \eqref{eqn:Cohn-Elkies-condition-2}. Then the density of any $\Lambda$-periodic sphere packing is bounded above by $$\frac{f(0)}{\widehat{f}(0)}\cdot \mathrm{vol}(B_d(0,1/2)).$$
\end{theorem}
```

:::proof "thm:Cohn-Elkies-general" (lean := "periodic_constant_eq_constant, periodic_constant_eq_periodic_constant_normalized")
The result follows immediately from Theorem
{uses "thm:periodic-packing-optimal"}[] and the Cohn-Elkies periodic theorem
{uses "thm:Cohn-Elkies-periodic"}[].
:::

```tex "thm:Cohn-Elkies-general" (slot := "proof")
\begin{proof}\uses{thm:Cohn-Elkies-periodic,thm:periodic-packing-optimal}\lean{periodic_constant_eq_constant, periodic_constant_eq_periodic_constant_normalized}\leanok
  The result follows immediately from Theorem~\ref{thm:periodic-packing-optimal} and \Cref{thm:Cohn-Elkies-periodic}.
\end{proof}
```

# The Shape of an Optimal Function

The main step in our proof of {bpref "MainTheorem"}[] is the explicit construction of an optimal function for $`d = 8`. Before stating what we shall prove, we record what _optimality_ forces upon such a function; this analysis, which follows the discussion in {citep CohnICM}[] (p. 8), dictates the entire construction of Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes].

```tex
The main step in our proof of \cref{MainTheorem} is the explicit construction of an optimal function for $d = 8$. Before stating what we shall prove, we record what \emph{optimality} forces upon such a function; this analysis, which follows the discussion in \cite[p.~8]{CohnICM}, dictates the entire construction of Section~\ref{sec: fourier double zeroes}.
```

Suppose $`f` is a Schwartz function satisfying `eqn:Cohn-Elkies-condition-1` and `eqn:Cohn-Elkies-condition-2` whose bound in Theorem {bpref "thm:Cohn-Elkies-periodic"}[] is attained by some $`\Lambda`-periodic packing with centres $`X`. Then every inequality in the proof of Theorem {bpref "thm:Cohn-Elkies-periodic"}[] must be an equality. In our case, our candidate packing is a lattice packing, so we set $`X = \Lambda`. Moreover, it is enough to find a radial function $`f`. Equality in `eqn: sharp X 1` then says that _$`f` vanishes at all non-zero lattice points_. By `eqn:Cohn-Elkies-condition-1`, those of norm $`> 1` must be _double_ zeroes of the radial profile of $`f`, since a sign change there would contradict $`f \leq 0` on $`\{\|x\| \geq 1\}`; at norm exactly $`1`, a simple zero is possible. Finally, equality in `eqn: sharp X 2` forces $`\widehat{f}(m) = 0` for all non-zero $`m \in \Lambda^*`; for $`\Lambda = \Lambda_8`, which is self-dual, these are the same points again.

```tex
Suppose $f$ is a Schwartz function satisfying \eqref{eqn:Cohn-Elkies-condition-1} and \eqref{eqn:Cohn-Elkies-condition-2} whose bound in Theorem~\ref{thm:Cohn-Elkies-periodic} is attained by some $\Lambda$-periodic packing with centres $X$. Then every inequality in the proof of Theorem~\ref{thm:Cohn-Elkies-periodic} must be an equality. In our case, our candidate packing is a lattice packing, so we set $X = \Lambda$. Moreover, it is enough to find a radial function $f$. Equality in \eqref{eqn: sharp X 1} then says that \emph{$f$ vanishes at all non-zero lattice points}. By \eqref{eqn:Cohn-Elkies-condition-1}, those of norm $> 1$ must be \emph{double} zeroes of the radial profile of $f$, since a sign change there would contradict $f \leq 0$ on $\{\|x\| \geq 1\}$; at norm exactly $1$, a simple zero is possible. Finally, equality in \eqref{eqn: sharp X 2} forces $\widehat{f}(m) = 0$ for all non-zero $m \in \Lambda^*$; for $\Lambda = \Lambda_8$, which is self-dual, these are the same points again.
```

Since the conditions `eqn:Cohn-Elkies-condition-1` and `eqn:Cohn-Elkies-condition-2` depend only on $`\norm{x}`, we may restrict our search to _radial_ functions (Definition {bpref "def:radial-function"}[]), and by Lemma {bpref "lemma:eigenfunction-decomposition"}[] it suffices to construct a $`+1`- and a $`-1`-eigenfunction of the Fourier transform, each with (double) zeroes at the appropriate lattice points, and take a suitable linear combination.

```tex
Since the conditions \eqref{eqn:Cohn-Elkies-condition-1} and \eqref{eqn:Cohn-Elkies-condition-2} depend only on $\norm{x}$, we may restrict our search to \emph{radial} functions (Definition~\ref{def:radial-function}), and by Lemma~\ref{lemma:eigenfunction-decomposition} it suffices to construct a $+1$- and a $-1$-eigenfunction of the Fourier transform, each with (double) zeroes at the appropriate lattice points, and take a suitable linear combination.
```

It will be convenient to work at the scale of $`\Lambda_8` itself, whose non-zero vectors have norms $`\sqrt{2n}`, $`n \geq 1`, rather than rescaling the lattice to separation $`1`. We therefore aim for the following.

```tex
It will be convenient to work at the scale of $\Lambda_8$ itself, whose non-zero vectors have norms $\sqrt{2n}$, $n \geq 1$, rather than rescaling the lattice to separation $1$. We therefore aim for the following.
```

:::theorem "thm:g" (parent := "ce_optimal_function") (uses := "thm:g1")
There exists a radial Schwartz function $`g:\R^8\to\R` which satisfies:
$$`g(x)\leq 0\text{ for } \|x\|\geq \sqrt{2}`
$$`\widehat{g}(x)\geq0\text{ for all } x\in\R^8`
$$`g(0)=\widehat{g}(0)=1.`
:::

```tex "thm:g"
\begin{theorem}\label{thm:g}\uses{thm:g1}
There exists a radial Schwartz function $g:\R^8\to\R$ which satisfies:
\begin{align}
g(x)&\leq 0\mbox{ for } \|x\|\geq \sqrt{2} \label{eqn:g1}\\
\widehat{g}(x)&\geq0\mbox{ for all } x\in\R^8\label{eqn:g2}\\
g(0)&=\widehat{g}(0)=1.\label{eqn:g3}
\end{align}
\end{theorem}
```

Theorem {bpref "thm:Cohn-Elkies-general"}[] applied to the rescaled function $`f(x):=g(\sqrt{2}\, x)`, which satisfies `eqn:Cohn-Elkies-condition-1` and `eqn:Cohn-Elkies-condition-2` with $`f(0)/\widehat{f}(0) = 16\, g(0)/\widehat{g}(0) = 16`, immediately implies {bpref "MainTheorem"}[]: recalling that $`\Vol{B_{2k}(0, r)} = r^{2k}\pi^k/k!` (a fact already available in Mathlib), the resulting bound is
$$`16 \cdot \Vol{B_8(0, 1/2)} = 16 \cdot \frac{1}{2^8}\cdot\frac{\pi^4}{24} = \frac{\pi^4}{384},`
which is precisely the density of the $`E_8` packing. In general the bound is $`g(0)/\widehat{g}(0)` times this density, so it is sharp precisely because of the normalisation `eqn:g3`: an optimal $`g` must satisfy $`g(0) = \widehat{g}(0)`.

```tex
Theorem \ref{thm:Cohn-Elkies-general} applied to the rescaled function $f(x):=g(\sqrt{2}\, x)$, which satisfies \eqref{eqn:Cohn-Elkies-condition-1} and \eqref{eqn:Cohn-Elkies-condition-2} with $f(0)/\widehat{f}(0) = 16\, g(0)/\widehat{g}(0) = 16$, immediately implies \cref{MainTheorem}: recalling that $\Vol{B_{2k}(0, r)} = r^{2k}\pi^k/k!$ (a fact already available in Mathlib), the resulting bound is
\[
  16 \cdot \Vol{B_8(0, 1/2)} = 16 \cdot \frac{1}{2^8}\cdot\frac{\pi^4}{24} = \frac{\pi^4}{384},
\]
which is precisely the density of the $E_8$ packing. In general the bound is $g(0)/\widehat{g}(0)$ times this density, so it is sharp precisely because of the normalisation \eqref{eqn:g3}: an optimal $g$ must satisfy $g(0) = \widehat{g}(0)$.
```
