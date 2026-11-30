import Verso
import VersoManual
import VersoBlueprint
import SpherePackingBlueprint.ToolchainWorkarounds
import SpherePackingBlueprint.Formalization

open Verso.Genre
open Verso.Genre.Manual hiding citep citet citehere
open Informal

set_option doc.verso true
set_option linter.style.longLine false


#doc (Manual) "Fourier Analysis" =>

:::group "fourier_setup"
Fourier transform and Schwartz-space preliminaries.
:::

:::group "poisson_formula"
Summability lemmas and Poisson summation over lattices.
:::

Recall the definition of a Fourier transform.

```tex
Recall the definition of a Fourier transform.
```

:::definition "def:Fourier-Transform" (parent := "fourier_setup") (lean := "FourierTransform.fourier")
The Fourier transform of an $`L^1`-function $`f:\R^d\to\C` is defined as
$$`\mathcal{F}(f)(y) = \widehat{f}(y) := \int_{\R^d} f(x)e^{-2\pi i \langle x, y \rangle} \,\mathrm{d}x, \quad y \in \R^d`
where
$`\langle x, y \rangle = \frac12\|x\|^2 + \frac12\|y\|^2 - \frac12\|x - y\|^2`
is the standard scalar product in $`\R^d`.
:::

```tex "def:Fourier-Transform"
\begin{definition}\label{def:Fourier-Transform}\lean{FourierTransform.fourier}\leanok
  The Fourier transform of an $L^1$-function $f:\R^d\to\C$ is defined as

  \[
    \mathcal{F}(f)(y) = \widehat{f}(y) := \int_{\R^d} f(x)e^{-2\pi i \langle x, y \rangle} \,\mathrm{d}x, \quad y \in \R^d
  \]

  where $\langle x, y \rangle = \frac12\|x\|^2 + \frac12\|y\|^2 - \frac12\|x - y\|^2$ is the standard scalar product in $\R^d$.
\end{definition}
```

The following computational result will be of use later on.

```tex
The following computational result will be of use later on.
```

:::lemma_ "lemma:Gaussian-Fourier" (parent := "fourier_setup") (lean := "fourier_gaussian_innerProductSpace") (uses := "def:Fourier-Transform")
For every $`z \in \h`, the Gaussian $`x \mapsto e^{\pi i \|x\|^2 z}` on $`\R^8` satisfies

$$`\mathcal{F}(e^{\pi i \|x\|^2 z})(y) = z^{-4}\,e^{\pi i \|y\|^2 \,(\frac{-1}{z}) }.`
:::

```tex "lemma:Gaussian-Fourier"
\begin{lemma}\label{lemma:Gaussian-Fourier}\uses{def:Fourier-Transform}\lean{fourier_gaussian_innerProductSpace}
  For every $z \in \h$, the Gaussian $x \mapsto e^{\pi i \|x\|^2 z}$ on $\R^8$ satisfies
  \begin{equation}
    \mathcal{F}(e^{\pi i \|x\|^2 z})(y) = z^{-4}\,e^{\pi i \|y\|^2 \,(\frac{-1}{z}) }.
  \end{equation}
\end{lemma}
```

:::proof "lemma:Gaussian-Fourier"
For any $`b \in \C` with $`\Re(b) > 0`, the Fourier transform of the Gaussian $`x \mapsto e^{-b\|x\|^2}` on a $`d`-dimensional inner product space is $`y \mapsto (\pi/b)^{d/2}\,e^{-\pi^2\|y\|^2/b}`. Taking $`d = 8` and $`b = -\pi i z`, which satisfies $`\Re(b) = \pi \Im(z) > 0`, we obtain

$$`\left(\frac{\pi}{-\pi i z}\right)^{4} e^{-\pi^2\|y\|^2/(-\pi i z)}     = z^{-4}\, e^{\pi i \|y\|^2(-1/z)},`

  where no branch-cut issues arise because the exponent $`d/2 = 4` is an integer.
:::

```tex "lemma:Gaussian-Fourier" (slot := "proof")
\begin{proof}
  For any $b \in \C$ with $\Re(b) > 0$, the Fourier transform of the Gaussian $x \mapsto e^{-b\|x\|^2}$ on a $d$-dimensional inner product space is $y \mapsto (\pi/b)^{d/2}\,e^{-\pi^2\|y\|^2/b}$. Taking $d = 8$ and $b = -\pi i z$, which satisfies $\Re(b) = \pi \Im(z) > 0$, we obtain
  \[
    \left(\frac{\pi}{-\pi i z}\right)^{4} e^{-\pi^2\|y\|^2/(-\pi i z)}
    = z^{-4}\, e^{\pi i \|y\|^2(-1/z)},
  \]
  where no branch-cut issues arise because the exponent $d/2 = 4$ is an integer.
\end{proof}
```

Of great interest to us will be a specific family of functions, known as Schwartz Functions. The Fourier transform behaves particularly well when acting on Schwartz functions. We elaborate in the following subsections.

```tex
Of great interest to us will be a specific family of functions, known as Schwartz Functions. The Fourier transform behaves particularly well when acting on Schwartz functions. We elaborate in the following subsections.
```

# On Schwartz Functions

:::definition "def:Schwartz-Space" (parent := "fourier_setup") (lean := "SchwartzMap")
A $`C^\infty` function $`f:\R^d\to\C` is called a *Schwartz function* if it decays to zero as $`\|x\|\to\infty` faster then any inverse power of $`\|x\|`, and the same holds for all partial derivatives of $`f`, ie, if for all $`k \in \N` and $`n \in \N^d`, there exists a constant $`C \in \R` such that for all $`x \in \R^d`, $`\norm{x}^k \cdot \abs{f^{(n)}(x)} \leq C`, where $`f^{(n)}` denotes the $`n`-th partial derivative of $`f`. The set of all Schwartz functions from $`\R^d` to $`\C` is called the *Schwartz space*. It is an $`\R`-vector space.
:::

```tex "def:Schwartz-Space"
\begin{definition}\label{def:Schwartz-Space}\lean{SchwartzMap}\leanok
A $C^\infty$~function $f:\R^d\to\C$ is called a \emph{Schwartz function} if it decays to zero as $\|x\|\to\infty$ faster then any inverse power of $\|x\|$, and the same holds for all partial derivatives of $f$, ie, if for all $k \in \N$ and $n \in \N^d$, there exists a constant $C \in \R$ such that for all $x \in \R^d$, $\norm{x}^k \cdot \abs{f^{(n)}(x)} \leq C$, where $f^{(n)}$ denotes the $n$-th partial derivative of $f$. The set of all Schwartz functions from $\R^d$ to $\C$ is called the \emph{Schwartz space}. It is an $\R$-vector space.
\end{definition}
```

:::lemma_ "lemma:Fourier-transform-is-automorphism" (parent := "fourier_setup") (lean := "SchwartzMap.fourierTransformCLM") (uses := "def:Fourier-Transform, def:Schwartz-Space")
The Fourier transform is a continuous linear automorphism of the space of
Schwartz functions.
:::

```tex "lemma:Fourier-transform-is-automorphism"
\begin{lemma}\label{lemma:Fourier-transform-is-automorphism}\lean{SchwartzMap.fourierTransformCLM}\uses{def:Fourier-Transform, def:Schwartz-Space}\leanok
  The Fourier transform is a continuous, linear automorphism of the space of Schwartz functions.
\end{lemma}
```

:::proof "lemma:Fourier-transform-is-automorphism"
We do not elaborate here, as the result already exists in Mathlib. We do,
however, mention that the Lean implementation defines a continuous linear
equivalence on the Schwartz space using the Fourier transform. The proof that
for any Schwartz function $`f`, its Fourier transform and its image under this
continuous linear equivalence are the same $`\R^d \to \R` function is stated
in Mathlib solely for the purpose of `rw` and `simp`, and is proved simply by
`rfl`.
:::

```tex "lemma:Fourier-transform-is-automorphism" (slot := "proof")
\begin{proof}\leanok
  We do not elaborate here as the result already exists in Mathlib. We do, however, mention that the Lean implementation \emph{defines} a continuous linear equivalence on the Schwartz space \emph{using} the Fourier transform (see \verb|SchwartzMap.fourierTransformCLM|). The `proof' that for any Schwartz function $f$, its Fourier transform and its image under this continuous linear equivalence are, indeed, the same $\R^d \to \R$ function, is stated in Mathlib solely for the purpose of \verb|rw| and \verb|simp| tactics, and is proven simply by \verb|rfl|.
\end{proof}
```

# Radial Functions and Fourier Eigenfunctions

The functions we construct in Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes] will be *radial*, and we record here the elementary facts about radial Schwartz functions that drive that construction.

```tex
The functions we construct in Section~\ref{sec: fourier double zeroes} will be \emph{radial}, and we record here the elementary facts about radial Schwartz functions that drive that construction.
```

:::definition "def:radial-function" (parent := "fourier_setup")
Let $`E` be a normed $`\R`-vector space. A function $`f : E \to \C` is *radial* if $`f(x) = f(y)` whenever $`\norm{x} = \norm{y}`.
:::

```tex "def:radial-function"
\begin{definition}\label{def:radial-function}
  Let $E$ be a normed $\R$-vector space. A function $f : E \to \C$ is \emph{radial} if $f(x) = f(y)$ whenever $\norm{x} = \norm{y}$.
\end{definition}
```

:::lemma_ "lemma:fourier-involution" (parent := "fourier_setup") (lean := "MagicFunction.a.Fourier.fourier_involution") (uses := "def:Schwartz-Space, lemma:Fourier-transform-is-automorphism")
For every Schwartz function $`f : \R^d \to \C` and every $`x \in \R^d`,

$$`\mathcal{F}(\mathcal{F}(f))(x) = f(-x).`
:::

```tex "lemma:fourier-involution"
\begin{lemma}\label{lemma:fourier-involution}\uses{def:Schwartz-Space, lemma:Fourier-transform-is-automorphism}\lean{MagicFunction.a.Fourier.fourier_involution}\leanok
  For every Schwartz function $f : \R^d \to \C$ and every $x \in \R^d$,
  \[
    \mathcal{F}(\mathcal{F}(f))(x) = f(-x).
  \]
\end{lemma}
```

:::proof "lemma:fourier-involution"
Schwartz functions are integrable with integrable Fourier transforms, so the Fourier inversion theorem (together with the identity $`\mathcal{F}^{-1}(f)(x) = \mathcal{F}(f)(-x)`) applies.
:::

```tex "lemma:fourier-involution" (slot := "proof")
\begin{proof}\leanok
  Schwartz functions are integrable with integrable Fourier transforms, so the Fourier inversion theorem (together with the identity $\mathcal{F}^{-1}(f)(x) = \mathcal{F}(f)(-x)$) applies.
\end{proof}
```

:::lemma_ "lemma:radial-fourier-inversion" (parent := "fourier_setup") (lean := "MagicFunction.a.Fourier.radial_inversion") (uses := "def:radial-function, lemma:fourier-involution")
If $`f : \R^d \to \C` is an even Schwartz function — in particular, if $`f` is radial — then $`\mathcal{F}(\mathcal{F}(f)) = f`.
:::

```tex "lemma:radial-fourier-inversion"
\begin{lemma}\label{lemma:radial-fourier-inversion}\uses{def:radial-function, lemma:fourier-involution}\lean{MagicFunction.a.Fourier.radial_inversion}\leanok
  If $f : \R^d \to \C$ is an even Schwartz function --- in particular, if $f$ is radial --- then $\mathcal{F}(\mathcal{F}(f)) = f$.
\end{lemma}
```

:::proof "lemma:radial-fourier-inversion"
Immediate from Lemma {bpref "lemma:fourier-involution"}[], since $`f(-x) = f(x)`.
:::

```tex "lemma:radial-fourier-inversion" (slot := "proof")
\begin{proof}\leanok
  Immediate from Lemma~\ref{lemma:fourier-involution}, since $f(-x) = f(x)$.
\end{proof}
```

Lemma {bpref "lemma:radial-fourier-inversion"}[] says that $`\mathcal{F}` is an involution on radial Schwartz functions, so such functions decompose into eigenfunctions of $`\mathcal{F}` with eigenvalues $`\pm 1`.

```tex
Lemma~\ref{lemma:radial-fourier-inversion} says that $\mathcal{F}$ is an involution on radial Schwartz functions, so such functions decompose into eigenfunctions of $\mathcal{F}$ with eigenvalues $\pm 1$.
```

:::lemma_ "lemma:eigenfunction-decomposition" (parent := "fourier_setup") (uses := "lemma:radial-fourier-inversion")
Let $`f : \R^d \to \C` be a radial Schwartz function. Then there exist unique functions $`f_+` and $`f_-` with $`f = f_+ + f_-`, $`\mathcal{F}(f_+) = f_+` and $`\mathcal{F}(f_-) = -f_-`, namely $`f_\pm = \frac12 (f \pm \widehat{f})`.
:::

```tex "lemma:eigenfunction-decomposition"
\begin{lemma}\label{lemma:eigenfunction-decomposition}\uses{lemma:radial-fourier-inversion}
  Let $f : \R^d \to \C$ be a radial Schwartz function. Then there exist unique functions $f_+$ and $f_-$ with $f = f_+ + f_-$, $\mathcal{F}(f_+) = f_+$ and $\mathcal{F}(f_-) = -f_-$, namely $f_\pm = \frac12 (f \pm \widehat{f})$.
\end{lemma}
```

:::proof "lemma:eigenfunction-decomposition"
Setting $`f_\pm := \frac12(f \pm \widehat{f})`, Lemma {bpref "lemma:radial-fourier-inversion"}[] gives $`\mathcal{F}(f_\pm) = \frac12(\widehat{f} \pm f) = \pm f_\pm`. Conversely, if $`f = f_+ + f_-` with $`\mathcal{F}(f_\pm) = \pm f_\pm`, then $`\widehat{f} = f_+ - f_-`, and solving the two equations recovers $`f_\pm = \frac12(f \pm \widehat{f})`.
:::

```tex "lemma:eigenfunction-decomposition" (slot := "proof")
\begin{proof}
  Setting $f_\pm := \frac12(f \pm \widehat{f})$, Lemma~\ref{lemma:radial-fourier-inversion} gives $\mathcal{F}(f_\pm) = \frac12(\widehat{f} \pm f) = \pm f_\pm$. Conversely, if $f = f_+ + f_-$ with $\mathcal{F}(f_\pm) = \pm f_\pm$, then $\widehat{f} = f_+ - f_-$, and solving the two equations recovers $f_\pm = \frac12(f \pm \widehat{f})$.
\end{proof}
```

This decomposition reduces the construction of the magic function in Section {ref "sec: g"}[Proof of the Optimal Function Inequalities] to the construction of one $`+1`- and one $`-1`-eigenfunction of $`\mathcal{F}`, which is carried out in Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes].

```tex
This decomposition reduces the construction of the magic function in Section~\ref{sec: g} to the construction of one $+1$- and one $-1$-eigenfunction of $\mathcal{F}$, which is carried out in Section~\ref{sec: fourier double zeroes}.
```

Another reason we are interested in Schwartz Functions is that they behave well under infinite sums. This will be useful to us when proving the Cohn-Elkies linear programming bound.

```tex
% Consider adding an example for expository effect (really not necessary, would be nice if time permits though)
Another reason we are interested in Schwartz Functions is that they behave well under infinite sums. This will be useful to us when proving the Cohn-Elkies linear programming bound.
```

# On the Summability of Schwartz Functions

We begin by stating a general summability result over specific subsets of
$`\R^d`.

```tex
We begin by stating a general summability result over specific subsets of $\R^d$.
```

:::lemma_ "lemma:inv-power-summable" (parent := "poisson_formula")
Let $`X \subset \R^d` be a set of sphere packing centres of separation $`1` that is periodic with some lattice $`\Lambda \subset \R^d`. Then, for any real $`k > d`,

$$`\sum_{x \in X} \frac{1}{\norm{x}^{k}} < \infty.`
:::

```tex "lemma:inv-power-summable"
\begin{lemma}\label{lemma:inv-power-summable}
  Let $X \subset \R^d$ be a set of sphere packing centres of separation $1$ that is periodic with some lattice $\Lambda \subset \R^d$. Then, for any real $k > d$,
  \[
    \sum_{x \in X} \frac{1}{\norm{x}^{k}} < \infty.
  \]
\end{lemma}
```

:::proof "lemma:inv-power-summable"
First, note that it does not matter how we number the countably many elements
of the discrete set $`X`: if we prove absolute convergence for one numbering,
we prove absolute convergence for any numbering. The idea is to bound the
sequence of partial sums by considering the volumes of concentric $`d`-spheres
of the appropriate radii, or scaled versions of a zero-centered fundamental
domain.
/- source paragraph break -/
Finish.
:::

```tex "lemma:inv-power-summable" (slot := "proof")
\begin{proof}
  First, note that it does not matter how we number the (countably many) elements of the discrete set $X$: if we prove absolute convergence for one numbering, we prove absolute convergence for \emph{any} numbering. The idea will be to bound the sequence of partial sums by considering the volumes of concentric $d$-spheres of the appropriate radii (or scaled versions of a $0$-centred fundamental domain).

  \todo{Finish!}

  % Number the elements of $X$ such that $\norm{x_1} \leq \norm{x_2} \leq \ldots$, and for all $R \in \N$, let $N_R$ be the largest index such that $\norm{x_{N_R}} \leq R$ (which exists because there can only be finitely many elements of $X$ in any ball of radius $R$). Define $S_R := \sum_{j=1}^{N_R} \norm{x_j}^{-k}$. If we can show that $S_R$ is a Cauchy sequence, we can show that $S_R$ (and therefore, $\sum_{j=1}^{\infty} \norm{x_j}^{-k}$) is convergent.

  % Fix $\eps > 0$. We need to find an $R \in \N$ such that for all $R < R_1 < R_2 \in \N$, $S_{R_2} - S_{R_1} < \eps$. We have that
  % \[
  %   0 \leq \sum_{j=N_{R_1}}^{N_{R_2}} \frac{1}{\norm{x_j}^k} \leq \frac{\Vol{\B_d(0, R_2)} - \Vol{B_d(0, R_1)}}{R_1^k} \leq \frac{c R_2^{d}}{R_1^k}
  % \]
  % for all $R > 1$. Then, for $k = d + 1$ (similarly for any $k > d$), we have some $c$ such that
  % \[
  %   0 \leq S_R \leq \frac{c}{R} \xrightarrow{R \to \infty} 0
  % \]
\end{proof}
```

The decaying property of Schwartz functions means that they can be compared
with the absolutely convergent power series above.

```tex
The decaying property of Schwartz functions means that they can be compared to the absolutely convergent power series above.
```

:::lemma_ "lemma:Schwartz-summable" (parent := "poisson_formula") (uses := "def:Schwartz-Space")
Let $`f : \R^d \to \C` be a Schwartz function and let
$`X \subset \R^d` be periodic with respect to some lattice
$`\Lambda \subset \R^d`. Then
$$`\sum_{x \in X} |f(x)| < \infty.`
:::

```tex "lemma:Schwartz-summable"
\begin{lemma}\label{lemma:Schwartz-summable}\uses{def:Schwartz-Space}
  Let $f : \R^d \to \C$ be a Schwartz function and let $X \subset \R^d$ be periodic with respect to some lattice $\Lambda \subset \R^d$. Then,
  \[
    \sum_{x \in X} |f(x)| < \infty.
  \]
\end{lemma}
```

:::proof "lemma:Schwartz-summable"
Without loss of generality, assume that $`0 \notin X`: if $`0 \in X`, we
can add the $`f(0)` term to the sum over nonzero elements of $`X`. We know
that for all $`k \in \N` there exists some constant $`C` such that
$`|f(x)| \leq C\norm{x}^{-k}` for all $`x \in \R^d`.
Choosing $`k` to be sufficiently large, we obtain
$$`\sum_{x \in X} |f(x)| \leq \sum_{x \in X} \frac{C}{\norm{x}^{k}} = C \sum_{x \in X} \frac{1}{\norm{x}^k} < \infty.`
:::

```tex "lemma:Schwartz-summable" (slot := "proof")
\begin{proof}
  Without loss of generality, assume that $0 \notin X$: if $0 \in X$, then we can add the $f(0)$ term to the sum over nonzero elements of $X$, which, if the sum over the nonzero elements converges absolutely, will be equal to the sum over all of $X$. Now, we know that for all $k \in \N$, there exists some constant $C$ such that $|f(x)| \leq C\norm{x}^{-k}$ for all $x \in \R^d$. Choosing $k$ to be sufficiently large, we see that
  \[
    \sum_{x \in X} |f(x)| \leq \sum_{x \in X} \frac{C}{\norm{x}^{k}} = C \sum_{x \in X} \frac{1}{\norm{x}^k} < \infty.
  \]
\end{proof}
```

We end with a crucial result on Schwartz functions, the statement of which
only makes sense because of the above result.

```tex
We end with a crucial result on Schwartz functions, the statement of which only makes sense because of the above result.
% Should probably include something about multiplying a Schwartz function by a negative exponential, either saying that the result is Schwartz (??) or by saying that it is summable. Both would be enough to make the RHS of the sum below converge absolutely.
```

:::theorem "thm:Poisson-summation-formula" (parent := "poisson_formula") (lean := "SchwartzMap.PoissonSummation_Lattices") (uses := "def:Fourier-Transform, def:Schwartz-Space, def:dual-lattice, lemma:Schwartz-summable, lemma:inv-power-summable")
Let $`\Lambda` be a lattice in $`\R^d`, and let $`f:\R^d\to\R` be a
Schwartz function. Then, for all $`v \in \R^d`,
$$`\sum_{\ell\in\Lambda}f(\ell + v) = \frac{1}{\Vol{\R^d/\Lambda}} \sum_{m\in\Lambda^*}\widehat{f}(m) e^{-2\pi i \ang{v, m}}.`
:::

```tex "thm:Poisson-summation-formula"
\begin{theorem}[Poisson summation formula]\label{thm:Poisson-summation-formula}\uses{def:Fourier-Transform, def:Schwartz-Space, lemma:Schwartz-summable, lemma:inv-power-summable, def:dual-lattice}\lean{SchwartzMap.PoissonSummation_Lattices}\leanok
  Let $\Lambda$ be a lattice in $\R^d$, and let $f:\R^d\to\R$ be a Schwartz function. Then, for all $v \in \R^d$,
  \[
    \sum_{\ell\in\Lambda}f(\ell + v) = \frac{1}{\Vol{\R^d/\Lambda}} \sum_{m\in\Lambda^*}\widehat{f}(m) e^{-2\pi i \ang{v, m}}.
  \]
\end{theorem}
```

:::proof "thm:Poisson-summation-formula"
One possible proof would be by induction on $`d`. However, there are numerous
nuances involved, particularly in manipulating nested infinite sums. Ideas
would be appreciated.
:::

```tex "thm:Poisson-summation-formula" (slot := "proof")
\begin{proof}
  One possible proof would be by induction on $d$. However, there are numerous nuances involved, particularly in manipulating nested infinite sums. Ideas would be appreciated.
\end{proof}
```

While the Poisson summation formula over lattices can be stated in greater
generality and probably should be formalised as such in Mathlib due to its many
applications, we stick with Schwartz functions because that should be
sufficient for our purposes.

```tex
While the Poisson Summation Formula over lattices can be stated in greater generality (and probably should be formalised as such in Mathlib due to the many applications it admits), we stick with Schwartz functions because that should be sufficient for our purposes.
```

# Radial Schwartz Functions from One-Dimensional Data
%%%
tag := "subsec:radial-schwartz-bridge"
%%%

Later, we will use Theorem {bpref "thm:Poisson-summation-formula"}[] to prove that certain functions $`a(x)` and $`b(x)`, defined in Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes], are eigenfunctions of the Fourier transform. To apply the theorem, we need to show that these functions are Schwartz. Both are of the form $`x \mapsto f(\|x\|^2)` for a function $`f : \R \to \C` given by contour integrals, so we want a criterion for Schwartzness of such compositions purely in terms of $`f`. This subsection provides one.

```tex
Later, we will use Theorem \ref{thm:Poisson-summation-formula} to prove that certain functions $a(x)$ and $b(x)$, defined in Section~\ref{sec: fourier double zeroes}, are eigenfunctions of the Fourier transform. To apply the theorem, we need to show that these functions are Schwartz. Both are of the form $x \mapsto f(\|x\|^2)$ for a function $f : \R \to \C$ given by contour integrals, so we want a criterion for Schwartzness of such compositions purely in terms of $f$. This subsection provides one.
```

The first ingredient is a composition theorem already in Mathlib.

```tex
The first ingredient is a composition theorem already in Mathlib.
```

:::lemma_ "lemma:schwartz-comp-normsq" (parent := "fourier_setup") (lean := "schwartzMap_multidimensional_of_schwartzMap_real") (uses := "def:Schwartz-Space, def:radial-function")
Let $`f \in \mathcal{S}(\R, \C)` be a Schwartz function. Then, for every $`d \in \N`, the radial function

$$`f_d : \R^d \to \C, \quad f_d(x) := f(\|x\|^2)`

  is a Schwartz function.
:::

```tex "lemma:schwartz-comp-normsq"
\begin{lemma}\label{lemma:schwartz-comp-normsq}\uses{def:Schwartz-Space, def:radial-function}\lean{schwartzMap_multidimensional_of_schwartzMap_real}\leanok
  Let $f \in \mathcal{S}(\R, \C)$ be a Schwartz function. Then, for every $d \in \N$, the radial function
  \[
    f_d : \R^d \to \C, \quad f_d(x) := f(\|x\|^2)
  \]
  is a Schwartz function.
\end{lemma}
```

:::proof "lemma:schwartz-comp-normsq"
Precomposition with a function of temperate growth that grows at least polynomially maps Schwartz functions to Schwartz functions. The function $`x \mapsto \|x\|^2` has temperate growth and satisfies the required lower bound $`\|x\| \le 1 + \|x\|^2`, so the composition $`f \circ \|\cdot\|^2` is Schwartz.
:::

```tex "lemma:schwartz-comp-normsq" (slot := "proof")
\begin{proof}\leanok
  Precomposition with a function of temperate growth that grows at least polynomially maps Schwartz functions to Schwartz functions. The function $x \mapsto \|x\|^2$ has temperate growth and satisfies the required lower bound $\|x\| \le 1 + \|x\|^2$, so the composition $f \circ \|\cdot\|^2$ is Schwartz.
\end{proof}
```

Lemma {bpref "lemma:schwartz-comp-normsq"}[] is not directly applicable to the functions of Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes]: the one-dimensional integrals defining them are *not* Schwartz on all of $`\R` — they grow exponentially as $`r \to -\infty`, and some of them are not even given by convergent integrals far to the left of the origin. However, only their behaviour on $`[0, \infty)` matters, since $`\|x\|^2 \geq 0`. The remedy is to multiply by a smooth cutoff before composing.

```tex
Lemma~\ref{lemma:schwartz-comp-normsq} is not directly applicable to the functions of Section~\ref{sec: fourier double zeroes}: the one-dimensional integrals defining them are \emph{not} Schwartz on all of $\R$ --- they grow exponentially as $r \to -\infty$, and some of them are not even given by convergent integrals far to the left of the origin. However, only their behaviour on $[0, \infty)$ matters, since $\|x\|^2 \geq 0$. The remedy is to multiply by a smooth cutoff before composing.
```

:::lemma_ "lemma:smooth-cutoff" (parent := "fourier_setup") (lean := "Real.smoothTransition")
There exists a smooth function $`\Theta : \R \to [0, 1]` such that $`\Theta(x) = 0` for $`x \leq -1` and $`\Theta(x) = 1` for $`x \geq 0`.
:::

```tex "lemma:smooth-cutoff"
\begin{lemma}\label{lemma:smooth-cutoff}\lean{Real.smoothTransition}
  There exists a smooth function $\Theta : \R \to [0, 1]$ such that $\Theta(x) = 0$ for $x \leq -1$ and $\Theta(x) = 1$ for $x \geq 0$.
\end{lemma}
```

:::proof "lemma:smooth-cutoff"
Take $`\Theta(x) := \theta(x + 1)`, where $`\theta` is the standard smooth transition function, which is smooth, takes values in $`[0,1]`, vanishes on $`(-\infty, 0]` and equals $`1` on $`[1, \infty)`. Explicitly, $`\theta(x) = \frac{\rho(x)}{\rho(x) + \rho(1-x)}` where $`\rho(x) = e^{-1/x}` for $`x > 0` and $`\rho(x) = 0` for $`x \leq 0`.
:::

```tex "lemma:smooth-cutoff" (slot := "proof")
\begin{proof}
  Take $\Theta(x) := \theta(x + 1)$, where $\theta$ is the standard smooth transition function, which is smooth, takes values in $[0,1]$, vanishes on $(-\infty, 0]$ and equals $1$ on $[1, \infty)$. Explicitly, $\theta(x) = \frac{\rho(x)}{\rho(x) + \rho(1-x)}$ where $\rho(x) = e^{-1/x}$ for $x > 0$ and $\rho(x) = 0$ for $x \leq 0$.
\end{proof}
```

Note that, being smooth and constant on both $`(-\infty, -1]` and $`[0, \infty)`, the function $`\Theta` has all of its derivatives supported in the compact interval $`[-1, 0]`; in particular $`\Theta` and all of its derivatives are (individually) bounded. Rescaling, for any $`\theta < 0` we obtain a smooth cutoff $`\Theta_\theta(x) := \Theta\left(\frac{2x}{-\theta}\right)` which vanishes for $`x \leq \theta/2`, equals $`1` for $`x \geq 0`, and transitions on $`[\theta/2, 0]`; for $`\theta = -2` this is $`\Theta` itself.

```tex
Note that, being smooth and constant on both $(-\infty, -1]$ and $[0, \infty)$, the function $\Theta$ has all of its derivatives supported in the compact interval $[-1, 0]$; in particular $\Theta$ and all of its derivatives are (individually) bounded. Rescaling, for any $\theta < 0$ we obtain a smooth cutoff $\Theta_\theta(x) := \Theta\left(\frac{2x}{-\theta}\right)$ which vanishes for $x \leq \theta/2$, equals $1$ for $x \geq 0$, and transitions on $[\theta/2, 0]$; for $\theta = -2$ this is $\Theta$ itself.
```

:::theorem "thm:cutoff-schwartz" (parent := "fourier_setup") (uses := "def:Schwartz-Space, lemma:smooth-cutoff")
Let $`\theta < 0` and let $`f : \R \to \C` be smooth on $`(\theta, \infty)` and such that for all $`k, n \in \N` there exists $`C \in \R` with

$$`x^{k} \cdot |f^{(n)}(x)| \leq C \quad \text{for all } x \geq 0.`

  Then $`\Theta_\theta \cdot f` (extended by zero where $`f` is undefined) is a Schwartz function on $`\R`; it agrees with $`f` on $`[0, \infty)` and vanishes on $`(-\infty, \theta/2]`.
:::

```tex "thm:cutoff-schwartz"
\begin{theorem}\label{thm:cutoff-schwartz}\uses{def:Schwartz-Space, lemma:smooth-cutoff}
  Let $\theta < 0$ and let $f : \R \to \C$ be smooth on $(\theta, \infty)$ and such that for all $k, n \in \N$ there exists $C \in \R$ with
  \[
    x^{k} \cdot |f^{(n)}(x)| \leq C \quad \text{for all } x \geq 0.
  \]
  Then $\Theta_\theta \cdot f$ (extended by zero where $f$ is undefined) is a Schwartz function on $\R$; it agrees with $f$ on $[0, \infty)$ and vanishes on $(-\infty, \theta/2]$.
\end{theorem}
```

:::proof "thm:cutoff-schwartz" (uses := "lemma:smooth-cutoff")
Write $`g := \Theta_\theta \cdot f`. The last two assertions are immediate from the corresponding properties of $`\Theta_\theta`.

  *Smoothness.* The open sets $`(-\infty, \theta/2)` and $`(\theta, \infty)` cover $`\R`. On the former, $`g` vanishes identically; on the latter, $`g` is a product of smooth functions. Since smoothness is a local property, $`g` is smooth on $`\R`.

  *Decay.* Fix $`k, n \in \N`. By the Leibniz rule,

$$`g^{(n)} = \sum_{j=0}^{n} \binom{n}{j}\, \Theta_\theta^{(j)}\, f^{(n-j)}.`

  We bound $`|x|^k\,|g^{(n)}(x)|` on three regions. For $`x \leq \theta/2`, $`g^{(n)}(x) = 0`. For $`x \geq 0`, the cutoff is constant, so $`\Theta_\theta^{(j)}(x) = 0` for all $`j \geq 1` and $`g^{(n)}(x) = f^{(n)}(x)`, which satisfies the required bound by hypothesis. Finally, on the compact interval $`[\theta/2, 0]`, the factor $`|x|^k` is bounded by $`|\theta/2|^k`, each $`\Theta_\theta^{(j)}` is bounded, and each $`f^{(n-j)}` is continuous on the compact set $`[\theta/2, 0] \subset (\theta, \infty)`, hence bounded. Taking the maximum of the three bounds completes the proof.
:::

```tex "thm:cutoff-schwartz" (slot := "proof")
\begin{proof}\uses{lemma:smooth-cutoff}
  Write $g := \Theta_\theta \cdot f$. The last two assertions are immediate from the corresponding properties of $\Theta_\theta$.

  \emph{Smoothness.} The open sets $(-\infty, \theta/2)$ and $(\theta, \infty)$ cover $\R$. On the former, $g$ vanishes identically; on the latter, $g$ is a product of smooth functions. Since smoothness is a local property, $g$ is smooth on $\R$.

  \emph{Decay.} Fix $k, n \in \N$. By the Leibniz rule,
  \[
    g^{(n)} = \sum_{j=0}^{n} \binom{n}{j}\, \Theta_\theta^{(j)}\, f^{(n-j)}.
  \]
  We bound $|x|^k\,|g^{(n)}(x)|$ on three regions. For $x \leq \theta/2$, $g^{(n)}(x) = 0$. For $x \geq 0$, the cutoff is constant, so $\Theta_\theta^{(j)}(x) = 0$ for all $j \geq 1$ and $g^{(n)}(x) = f^{(n)}(x)$, which satisfies the required bound by hypothesis. Finally, on the compact interval $[\theta/2, 0]$, the factor $|x|^k$ is bounded by $|\theta/2|^k$, each $\Theta_\theta^{(j)}$ is bounded, and each $f^{(n-j)}$ is continuous on the compact set $[\theta/2, 0] \subset (\theta, \infty)$, hence bounded. Taking the maximum of the three bounds completes the proof.
\end{proof}
```

:::corollary "cor:schwartz-of-nonneg-decay" (parent := "fourier_setup") (uses := "lemma:schwartz-comp-normsq, thm:cutoff-schwartz")
Let $`\theta < 0` and let $`f : \R \to \C` be as in Theorem {bpref "thm:cutoff-schwartz"}[]. Then, for all $`d \in \N`, the function

$$`f_d : \R^d \to \C, \quad f_d(x) := f(\|x\|^2)`

  is a Schwartz function.
:::

```tex "cor:schwartz-of-nonneg-decay"
\begin{corollary}\label{cor:schwartz-of-nonneg-decay}\uses{thm:cutoff-schwartz, lemma:schwartz-comp-normsq}
  Let $\theta < 0$ and let $f : \R \to \C$ be as in Theorem~\ref{thm:cutoff-schwartz}. Then, for all $d \in \N$, the function
  \[
    f_d : \R^d \to \C, \quad f_d(x) := f(\|x\|^2)
  \]
  is a Schwartz function.
\end{corollary}
```

:::proof "cor:schwartz-of-nonneg-decay" (uses := "lemma:schwartz-comp-normsq, thm:cutoff-schwartz")
Since $`\|x\|^2 \geq 0` and $`\Theta_\theta = 1` on $`[0, \infty)`, we have $`f_d = (\Theta_\theta f) \circ \|\cdot\|^2` as functions on $`\R^d`. The inner function $`\Theta_\theta f` is Schwartz by Theorem {bpref "thm:cutoff-schwartz"}[], so Lemma {bpref "lemma:schwartz-comp-normsq"}[] applies.
:::

```tex "cor:schwartz-of-nonneg-decay" (slot := "proof")
\begin{proof}\uses{thm:cutoff-schwartz, lemma:schwartz-comp-normsq}
  Since $\|x\|^2 \geq 0$ and $\Theta_\theta = 1$ on $[0, \infty)$, we have $f_d = (\Theta_\theta f) \circ \|\cdot\|^2$ as functions on $\R^d$. The inner function $\Theta_\theta f$ is Schwartz by Theorem~\ref{thm:cutoff-schwartz}, so Lemma~\ref{lemma:schwartz-comp-normsq} applies.
\end{proof}
```

In the formalisation, the Schwartz structures on $`a` and $`b` are built exactly this way: the one-dimensional integrals are multiplied by a smooth cutoff (with $`\theta = -2` for $`a` and $`\theta = -1` for $`b`, matching the regions where the corresponding integrals converge; see Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes]), and the resulting Schwartz functions on $`\R` are transported to $`\R^8` via Lemma {bpref "lemma:schwartz-comp-normsq"}[]. The cutoff is invisible after composing with $`\|\cdot\|^2`, so the resulting Schwartz functions are *equal* to the radial functions defined in Section {ref "sec: fourier double zeroes"}[Fourier Eigenfunctions with Double Zeroes].

```tex
In the formalisation, the Schwartz structures on $a$ and $b$ are built exactly this way: the one-dimensional integrals are multiplied by a smooth cutoff (with $\theta = -2$ for $a$ and $\theta = -1$ for $b$, matching the regions where the corresponding integrals converge; see Section~\ref{sec: fourier double zeroes}), and the resulting Schwartz functions on $\R$ are transported to $\R^8$ via Lemma~\ref{lemma:schwartz-comp-normsq}. The cutoff is invisible after composing with $\|\cdot\|^2$, so the resulting Schwartz functions are \emph{equal} to the radial functions defined in Section~\ref{sec: fourier double zeroes}.
```
