# A Counterexample to the Secant-Transfer Propositions of Casarotti and Postinghel

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/casarotti-postinghel-2301-05276-transfer>
- **Source problem:** arXiv:2301.05276
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Casarotti and Postinghel (Proc.\ London Math.\ Soc.\ 2024; arXiv:2301.05276) deduce the secant non-defectivity of the variety $V^k_{n,d}$ of $k$-th powers of degree-$d$ forms from the expected dimension of a linear system of degree-$k$ hypersurfaces containing the Veronese variety $V_{n,d}$ and double at general points. The bridge is their Proposition~2.16, derived from the general projection statement Proposition~2.15. We show that both propositions are false as stated. For ternary quadrics, cubes and five points, $(n,d,k,h)=(2,2,3,5)$, the secant variety $\Sec_5(V^3_{2,2})$ fills $\PP^{27}$, while for *every* five points of $\PP^5$ the linear system $\LL_5(V_{2,2},2^5)$, whose expected dimension is $0$, contains the reducible cubic $L\cdot Q$, with $L$ a hyperplane through the points and $Q$ a quadric through $V_{2,2}$ and the points. We also locate the step in the proof of Proposition~2.15 that fails.

## Introduction

Let $R=\C[x_0,\dots,x_n]$ and $N=N_d=\binom{n+d}{n}-1$, so that $\PP^N=\PP(R_d)$. The variety
$V^k_{n,d}=\{[G^k] : G\in R_d\}\subset\PP(R_{dk})$ of $k$-th powers of forms of degree $d$ governs the Waring problem for powers of forms of Fr\"oberg, Ottaviani and Shapiro~\cite{FOS}. Casarotti and Postinghel~\cite{CP} study its secant varieties. Their main non-defectivity result \cite[Theorem~1.1]{CP} states that $V^k_{n,d}$ is not $h$-defective when $k\ge3$ and $h\le\frac{1}{N+1}\binom{N+k-3}{N}$. It is proved as \cite[Corollary~5.3]{CP}: from \cite[Theorem~5.2]{CP}, which says that the linear system
\[
\LL_{N}(V_{n,d},2^h)=H^0\bigl(\PP^N,\ \mathcal O_{\PP^N}(k)\otimes\mathcal I_{V_{n,d}}\otimes\mathcal I_{p_1^2,\dots,p_h^2}\bigr)
\]
of degree-$k$ hypersurfaces containing the Veronese variety $V_{n,d}=\nu_d(\PP^n)$ and singular at $h$ general points has the expected dimension, together with the following two statements, \cite[Propositions~2.15 and~2.16]{CP} (numbering of the arXiv version).

- [(2.15)] *Let $X\subset\PP^N$ be a smooth non-degenerate projective variety, $\PP^N=\langle\FF,\EE\rangle$ with $\FF,\EE$ skew linear subspaces, and $\pi_\EE\colon\PP^N\dashrightarrow\FF$, $\pi_\FF\colon\PP^N\dashrightarrow\EE$ the projections. If the projections restricted to $X$ are generically finite and $\LL_{h,X*$ has the expected dimension, then $\LL_{h,\pi_\FF(X)}$ has the expected dimension if and only if $\LL_{h,\pi_\EE(X)}$ has the expected dimension.}

- [(2.16)] *For general $p_1,\dots,p_h\in\PP^N$, the linear system $\LL_N(V_{n,d*,2^h)$ has the expected dimension if and only if $\Sec_h(V^k_{n,d})$ has the expected dimension.}

Here $\LL_{h,Y}$ is the system of hyperplane sections of $Y$ singular at $h$ general points of $Y$; for $Y$ of dimension $r$ spanning $\PP^M$ its expected (vector space) dimension is $\max\{0,\,M+1-(r+1)h\}$ \cite[\S2]{CP}, and by Terracini's lemma it has the expected dimension exactly when $\Sec_h(Y)$ has the expected dimension $\min\{M,\,h(r+1)-1\}$.

*Conventions.* As in \cite{CP}, $n$ is the dimension of $\PP^n$ (so ternary forms have $n=2$), and every dimension of a linear system below is the dimension of its vector space of sections; \cite{CP} write $-1$ for an empty projective system, which is our $0$.

**Theorem.** 
Propositions~2.15 and~2.16 of \cite{CP} are false. For $(n,d,k,h)=(2,2,3,5)$:

- $\Sec_5(V^3_{2,2})=\PP(R_6)=\PP^{27}$, which is the expected dimension;

- for every $p_1,\dots,p_5\in\PP^5$ we have $\dim\LL_5(V_{2,2},2^5)\ge1$, while the expected dimension is $\max\{0,\,28-5\cdot6\}=0$.

The same data, with $X=\nu_3(\PP^5)\subset\PP^{55}$ and the splitting $\PP^{55}=\langle\FF,\EE\rangle$ used in~\cite{CP}, satisfies all hypotheses of Proposition~2.15 but not its conclusion.

The direction of Proposition~2.16 used in Corollary~5.3 (expected dimension of the linear system implies non-defectivity) is not contradicted by Theorem~(thm:main), and the case $(2,2,3,5)$ lies outside the range of \cite[Theorem~1.1]{CP}, which is empty for $(n,d,k)=(2,2,3)$. However, the only published proof of that direction is the rank--nullity argument of Proposition~2.15, and Section~(sec:flaw) shows that this argument is invalid in either direction. So the deduction of Theorem~1.1 from Theorem~5.2 is incomplete as published; whether Theorem~1.1 itself holds is not decided here.

## The setup for ternary quadrics

Let $W=\C^3$ and $U=R_2$, which we identify with symmetric $3\times3$ matrices via $A\leftrightarrow Q_A(x)=x^{\top}Ax$, using coordinates $(A_{00},A_{01},A_{02},A_{11},A_{12},A_{22})$ on $\PP^5=\PP(U)$. Then $V=V_{2,2}$ is the locus of rank-one matrices. Its homogeneous ideal in degree two contains the six $2\times2$ minors, which are the entries of the adjugate $\adj(A)$; we write $\adj_1,\dots,\adj_6$ for the upper-triangular entries. They are linearly independent, since each contains a monomial occurring in no other.

Following \cite[\S2]{CP}, put $X=\nu_3(\PP^5)\subset\PP(\Sym^3U)=\PP^{55}$, let $m\colon\Sym^3U\to R_6$ be multiplication, let $\hF\subset\Sym^3U$ be the span of the cone over $\nu_3(V)$, and let $\hE=\ker m$. Since $m$ maps $\hF$ onto $R_6$, and $\dim\hF\le\dim\Sym^6W^{*}=28$ because $\hF$ is spanned by the values of the degree-six map $\ell\mapsto(\ell^2)^3$ on $W^{*}$, we have $\Sym^3U=\hF\oplus\hE$ with both summands of dimension $28$. Set $\FF=\PP(\hF)$ and $\EE=\PP(\hE)$. Then:

- $\pi_\EE\circ\nu_3$ is $[G]\mapsto[G^3]$, with image $V^3_{2,2}\subset\PP(R_6)$. It is injective, since $G^3=cH^3$ forces $G\in\C H$ by unique factorization.

- The annihilator $\hF^{\perp}\subset\Sym^3U^{*}$ is the space $I(V)_3$ of cubics on $\PP^5$ vanishing on $V$, of dimension $56-28=28$. So $\pi_\FF\circ\nu_3$ is the rational map $\varphi$ given by the complete linear system $|I(V)_3|$ (this is \cite[Lemma~2.12]{CP}).

The $36$ cubics $A_{a}\adj_b$ lie in $I(V)_3$, because $\adj(A)=0$ when $\operatorname{rk}A\le1$. Hence the map
\[
\Phi\colon[A]\longmapsto\bigl[\vect(A)\,\vect(\adj A)^{\top}\bigr]\in\PP(\mathrm{Mat}_{6\times6})
\]
factors as a linear projection of $\varphi$. Since $\Phi$ is injective on matrices of rank at least two (the column space of the rank-one matrix $\Phi(A)$ recovers $[A]$), $\varphi$ is generically injective. Thus both projections restricted to $X$ are generically finite, and $X$ is smooth and non-degenerate.

Let $G_1,\dots,G_5\in U$ be general, with $p_i=[G_i]$, and let $T=\sum_i G_i^{2}\cdot U\subset\Sym^3U$ be the span of the affine tangent spaces to the cone over $X$ at the points $\nu_3(p_i)$. Linear forms on $\Sym^3U$ are cubics on $U$, and a cubic is singular at $p_i$ exactly when it annihilates $G_i^2\cdot U$. Because both projections are generically finite and we work in characteristic zero, at general points the tangent spaces of $\pi_\EE(X)$ and $\pi_\FF(X)$ are the projections of those of $X$. Therefore
\begin{equation}
\LL_{5,X}=T^{\perp},\qquad
\LL_{5,\pi_\EE(X)}=T^{\perp}\cap\hE^{\perp}\cong m(T)^{\perp},\qquad
\LL_{5,\pi_\FF(X)}=T^{\perp}\cap\hF^{\perp}=\LL_5(V_{2,2},2^5),
\end{equation}
where $m(T)=\sum_iG_i^2R_2\subset R_6$. The expected dimensions are $56-30=26$, $\max\{0,28-30\}=0$ and $\max\{0,28-30\}=0$.

## The obstruction: a reducible cubic

The naive count treats the $30$ conditions imposed by five double points on the $28$-dimensional space $I(V)_3$ as independent. But $I(V)_3$ contains the products of linear forms with quadrics through $V$. A product $L\cdot Q$ is singular wherever both factors vanish, and each factor only has to pass through five points.

**Proposition.** 
For every $p_1,\dots,p_5\in\PP^5$, the space $\LL_5(V_{2,2},2^5)$ contains a nonzero cubic of the form $L\cdot Q$ with $L$ linear and $Q\in\langle\adj_1,\dots,\adj_6\rangle$. In particular $\dim\LL_5(V_{2,2},2^5)\ge1$.

**Proof.** 
Vanishing at five points is five linear conditions on the six-dimensional space of linear forms, so there is a nonzero linear form $L$ with $L(p_i)=0$ for all $i$. In the same way there is a nonzero $Q=\sum_r\beta_r\adj_r$, nonzero because the $\adj_r$ are independent, with $Q(p_i)=0$ for all $i$. The cubic $F=LQ$ is nonzero and vanishes on $V$ because $Q$ does. At each $p_i$ we have $F(p_i)=0$ and $\nabla F(p_i)=Q(p_i)\nabla L+L(p_i)\nabla Q(p_i)=0$, so $F$ is singular at $p_i$.

**Proposition.** 
For five general points, $\dim\LL_{5,X}=26$ and $\Sec_5(V^3_{2,2})=\PP^{27}$. In particular $\LL_{5,X}$ and $\LL_{5,\pi_\EE(X)}$ have the expected dimension.

**Proof.** 
Both statements are open conditions on $(G_1,\dots,G_5)$, so it suffices to check them at one point. Take
\begin{gather*}
A_1=(1,0,0,1,0,1),\quad A_2=(1,1,0,2,1,3),\quad A_3=(2,-1,1,1,2,-1),\\
A_4=(0,1,2,-1,1,2),\quad A_5=(3,1,-2,2,-1,1)
\end{gather*}
in the coordinates above (all five are invertible), and $G_i=Q_{A_i}$.

The $30$ conditions ``all first partials vanish at $p_i$'' on the $56$-dimensional space of cubics form an integer $30\times56$ matrix of rank $30$. A $30\times30$ minor is invertible modulo~$5$. Euler's identity makes vanishing at $p_i$ redundant, so $\dim\LL_{5,X}=26$ at this point, and hence at general points, since the dimension is always at least $56-30$ and is upper semicontinuous. This also agrees with the Alexander--Hirschowitz theorem~\cite{AH}.

The $30$ sextics $G_i^2\mu$, with $\mu$ running over the quadratic monomials, span $R_6$: their $30\times28$ coefficient matrix has a $28\times28$ minor invertible modulo~$5$. So the differential $(\dot G_i)_i\mapsto3\sum_iG_i^2\dot G_i$ of the affine secant map $(G_1,\dots,G_5)\mapsto\sum_iG_i^3$ is surjective at $(G_i)$. The map is therefore dominant, which gives $\Sec_5(V^3_{2,2})=\PP^{27}$ and $m(T)=R_6$.

**Proof (Proof of Theorem~(thm:main)).** 
Part (1) is Proposition~(prop:nondef) and part (2) is Proposition~(prop:defect). Together they contradict Proposition~2.16 of \cite{CP}: the secant variety has the expected dimension but the linear system does not. For Proposition~2.15, Section~2 verifies the hypotheses on $X$ and on the projections, and Proposition~(prop:nondef) shows that $\LL_{5,X}$ has the expected dimension. By (eq:dict) and Proposition~(prop:nondef), $\LL_{5,\pi_\EE(X)}=m(T)^{\perp}=0$ has the expected dimension. By (eq:dict) and Proposition~(prop:defect), $\LL_{5,\pi_\FF(X)}=\LL_5(V_{2,2},2^5)\ne0$ does not.

**Remark.** 
By the companion computation, the $30$ singularity conditions at $A_1,\dots,A_5$ have rank exactly $27$ on $I(V)_3$. So for general points $\LL_5(V_{2,2},2^5)$ is one-dimensional, spanned by $L\cdot Q$.

Geometrically, the $36$ cubics $A_a\adj_b$ span all of $I(V)_3$ (an exact rank computation), so $\pi_\FF(X)$ is the image of $\Phi$. This is the Segre image of the classical variety of complete conics~\cite{Semple}, the closure of $\{([A],[\adj A])\}\subset\PP^5\times\PP^5$. In this model the defect is visible as rank. Every point of $\Phi$ is a rank-one $6\times6$ matrix, so every point of $\Sec_5$ is a singular matrix. Yet the sum of the six points $\Phi(B_j)$, with $B_j$ the matrices $(0,0,0,1,0,1)$, $(1,0,0,0,0,1)$, $(1,0,0,1,0,0)$, $(0,1,0,0,0,1)$, $(0,0,1,1,0,0)$, $(1,0,0,0,1,0)$, has determinant $-2$. So $\Sec_5(\pi_\FF(X))$ lies in the hypersurface $\{\det=0\}$, which does not contain the linear span. The hyperplane given by Proposition~(prop:defect) is $\{M:\alpha^{\top}M\beta=0\}$, where $\alpha$ and $\beta$ are the coefficient vectors of $L$ and $Q$.

## Where the proof of Proposition 2.15 breaks

In the notation of (eq:dict), write $\Sym^3U^{*}=\hE^{\perp}\oplus\hF^{\perp}$ and let $\pi\colon T^{\perp}\to\hE^{\perp}$ be the projection along $\hF^{\perp}$. In the general setting this is the map $\pi\colon\LL_{h,X}\to\LL_{h,X}\otimes\mathcal I_\EE$ in the proof of \cite[Prop.~2.15]{CP}. Its kernel is $T^{\perp}\cap\hF^{\perp}=\LL_{h,\pi_\FF(X)}$, as claimed there. The proof then applies rank--nullity with the image taken to be $\LL_{h,\pi_\EE(X)}=T^{\perp}\cap\hE^{\perp}$. In fact
\[
\operatorname{im}\pi=(T^{\perp}+\hF^{\perp})\cap\hE^{\perp},
\]
which contains $T^{\perp}\cap\hE^{\perp}$. Equality holds exactly when $T^{\perp}=(T^{\perp}\cap\hE^{\perp})\oplus(T^{\perp}\cap\hF^{\perp})$, that is, when $T=(T\cap\hE)\oplus(T\cap\hF)$, and this fails for general tangent spans.

The identity the argument would give, $\dim\LL_{h,X}=\dim\LL_{h,\pi_\EE(X)}+\dim\LL_{h,\pi_\FF(X)}$, cannot hold even for expected values: with $r=\dim X$ and all three values positive, the left side is $(N+1)-(r+1)h$ and the right side is $(N+1)-2(r+1)h$. In our example $\dim T^{\perp}=26$ and $\ker\pi$ is one-dimensional, so $\operatorname{im}\pi$ has dimension $25$, while $T^{\perp}\cap\hE^{\perp}=0$.

The two conditions really concern different intersections: $\LL_{h,\pi_\FF(X)}$ is controlled by $T\cap\hF$ and $\Sec_h(\pi_\EE(X))$ by $T\cap\hE$. Here $\dim(T\cap\hE)=30-28=2$, the generic value, while $\dim(T\cap\hF)=30+28-55=3$ exceeds the generic value $2$.

## Trust boundary

*(A) By hand:* the setup and dictionary (eq:dict) (which use Lemma~2.12 of \cite{CP} and Terracini's lemma), generic finiteness of both projections, the passage from one explicit point to general points, and Section~(sec:flaw).
*(B) Hand-checkable:* Proposition~(prop:defect) for all five-tuples, the invertibility of $A_1,\dots,A_5$, and the $6\times6$ determinant $-2$.
*(C) Machine-checked:* a Lean proof, checked with standard axioms only, establishes in explicit coordinates that $\dim I(V)_3=28$; that $\dim\LL_5(V_{2,2},2^5)\ge1$ for every $p\in(\C^6)^5$; that at the witness $A_1,\dots,A_5$ the ambient system has dimension $26$ and $\sum_iG_i^2R_2=R_6$ (rank certificates by explicit inverses modulo~$5$); and the two determinant statements of the Remark. The Lean statement does not formalize Propositions~2.15 and~2.16 themselves, nor Terracini's lemma or semicontinuity. The exact dimension $1$ and the spanning of $I(V)_3$ by the $36$ cubics are checked by exact integer arithmetic in the companion scripts.

## Verification and Acknowledgments

The language model Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the main result is archived at <https://doi.org/10.5281/zenodo.25203967>.

## References

- **[AH]** J. Alexander and A. Hirschowitz,
*Polynomial interpolation in several variables*,
J. Algebraic Geom. **4** (1995), no.~2, 201--222.

- **[CP]** A. Casarotti and E. Postinghel,
*Waring identifiability for powers of forms via degenerations*,
Proc. Lond. Math. Soc. (3) **128** (2024), no.~1, e12579;
[arXiv:2301.05276](https://arxiv.org/abs/2301.05276).

- **[FOS]** R. Fr\"oberg, G. Ottaviani and B. Shapiro,
*On the Waring problem for polynomial rings*,
Proc. Natl. Acad. Sci. USA **109** (2012), no.~15, 5600--5602.

- **[Semple]** J. G. Semple,
*On complete quadrics*,
J. London Math. Soc. **23** (1948), no.~4, 258--267.
