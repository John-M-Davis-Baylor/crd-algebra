# Prior work on products and multipliers of $C^2_{\mathrm{rd}}$

**Finding.** I found no statement of either exact equivalence in the sources I could inspect. The failure of product closure is already documented, and classical results cover much of the proof. Priority remains open. The most distinctive result to emphasize is the test for a single multiplier and its description by gap endpoints under a geometric hypothesis.

## What would count as an earlier result?

Write $S=\mathbb T^\kappa$, $A=C^2_{\mathrm{rd}}(\mathbb T)$, $B=C^1_{\mathrm{rd}}(S)$, and $e(t)=t$. Use the AFTS convention of successive truncations. In a condition involving $B$, restrict the original $\sigma_{\mathbb T}$ and $\mu_{\mathbb T}$ to $S$ before differentiating on $S$. Recomputing the jump on $S$ changes the test on $[0,1]\cup\{2\}$.

| Result in the note | Assessment |
|---|---|
| $A$ is closed under multiplication exactly when $e^2\in A$, equivalently $\sigma_{\mathbb T}$ or $\mu_{\mathbb T}$ belongs to $B$ after restriction. | **Most exposed to prior work.** The identity $(e^2)^\Delta=e+\sigma$ makes necessity immediate. Sufficiency follows quickly from the product rule and the restriction lemma. An assumption of affine jump covers a special case. |
| For $f\in A$, $fA\subseteq A$ exactly when $ef\in A$, equivalently $f^\sigma\in B$ or $\mu_{\mathbb T}f^\Delta\in B$. | **Strongest general formulation.** The higher Leibniz formula points to $f^\sigma$. The converse and the reduction of a universal quantifier to one test are worth stating explicitly. A paper could contain the result under shift regularity without using the word “multiplier”. |
| For $f,g\in A$, $fg\in A$ exactly when $\mu_{\mathbb T}f^\Delta g^\Delta\in B$. | The identity behind it is classical. The equivalence retains cancellations between the factors even when neither is a multiplier. |
| At a left-dense, right-scattered $t$, a product in $A$ forces $f^\Delta(t)g^\Delta(t)=0$. If every right-scattered point is left-dense, the condition suffices at all gaps and multipliers are exactly the members of $A$ taking equal values at each pair of gap endpoints. | **Most distinctive special case.** Related literature and formalizations discuss a jump discontinuity or equality at gap endpoints. I found no characterization of pointwise multipliers by this condition in the material checked. The geometric hypothesis matters. |

A short derivation explains the caution about priority. Once $f,g\in A$ restrict to members of $B$, the identity

$$
(ef)^\Delta=e f^\Delta+f^\sigma
$$

makes $ef\in A$ equivalent to $f^\sigma\in B$. Then $(fg)^\Delta=f^\Delta g+f^\sigma g^\Delta$ gives $fg\in A$ for every $g\in A$. Taking $f=e$ tests the whole class. The same argument can be present implicitly in work on iterated derivatives. The note's contribution is the precise equivalence with the endpoint conventions checked.

**Suggested wording.** “We characterize pointwise multipliers of $C^2_{\mathrm{rd}}$ by testing against the coordinate function. In particular, the class is closed under multiplication if and only if it contains the coordinate square.” Avoid claims of first discovery or of an error in the book.

## Closest comparisons

1. **Bohner and Peterson, *Dynamic Equations on Time Scales* (2001), Definition 1.27 and Theorem 1.32.** I checked the [AFTS Chapter 1 blueprint](https://github.com/timescales-lean/TimeScales/blob/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2/blueprint/src/ch01_calculus.tex#L323) and [Lean Leibniz formula](https://github.com/timescales-lean/TimeScales/blob/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2/TimeScales/Taylor.lean#L1289). At order two, the intermediate expressions for the first factor are $f$, $f^\Delta$ and $f^\sigma$. The formalized formula assumes their differentiability on the appropriate scales and two derivatives of $g$. It gives neither a converse nor the rd-continuity test. The [restriction theorem](https://github.com/timescales-lean/TimeScales/blob/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2/TimeScales/Taylor.lean#L906) already supplies the derivative compatibility used in Lemma 1. A [public worked solution to Exercise 1.36(i)](https://github.com/jacobhauck/MST-Coursework/blob/e4eee144e5d4536d287c61b3774d825dcfabec1f/Math%206330/Homework%201/main.tex) derives $(f^\sigma)^\Delta=(1+\mu^\Delta)(f^\Delta)^\sigma$ assuming the relevant differentiability. That is secondary evidence. The printed book was unavailable for direct comparison.

2. **A. Yantır and Ü. Ufuktepe, [*Basic Calculus on Time Scale with Mathematica*](https://github.com/TesfamariamAbuhay/TopicModeling/blob/e70e8705c069715b6fe02bca4e8d52d25f5b51cb/TopicModelingICCS/Data/ICCS_2003_26570821.txt), ICCS 2003, pp. 821–827.** I read a full-text extraction. Proposition 1 (pp. 823–824) uses points approaching from the left to show the obstruction to differentiating $\sigma$ at a gap. The extracted hypothesis concerning the minimum conflicts with that step, so check the typeset page before quoting it. Theorem 2(3) (p. 826) gives the shifted first-order product rule. In Example 2 (p. 827), a quotient computation includes $h(x)=x^2$ on $[5,10]\cup\{12,18\}$ and $h^\Delta(10)=22$. The left limit of $20$ follows directly from the interval formula. This already contains the ingredients of a counterexample. I found no general algebra or multiplier test in the paper.

3. **L. Bourdin, [*Non shifted calculus of variations on time scales with Nabla-differentiable Sigma*](https://arxiv.org/abs/1302.3623), J. Math. Anal. Appl. 411 (2014), 543–554.** The [archived abstract](https://github.com/HeinrichHartmann/arxiv_meta/blob/1d3cff6680c912137a7f243d363079dd33fb5cb4/2016/2016-01-14.json) identifies a sharp hypothesis on the **nabla** derivative of the forward jump for a differential Euler–Lagrange equation. Our criterion uses the **delta** derivative on the first truncation and requires rd-continuity. The example below separates these hypotheses. The full text could contain related lemmas.

4. **[CantorCalculus.lean](https://github.com/DNYoussef/gcc-lean-lab/blob/4219a9de19043b9fc1aa500d61e3549369e19283/parts/gk/GKRelatives/CantorCalculus.lean).** The declarations `compatible_iff_jumps` and `secondFTC_iff` use the same endpoint equality for a fundamental theorem involving differentiation with respect to Cantor mass. This is a related geometric condition in a different calculus. The code supplies a comparison only and establishes no publication priority.

## Why differentiability alone does not settle the question

This is a comparison worked out for this review. It is outside the Lean-checked note and carries no priority claim.

Let $h_n=(2+(-1)^n)/n^2$ and $a_n=\sum_{k=n}^\infty h_k$ for $n\geq1$. Put

$$
\mathbb T=\{-1,0\}\cup\{a_n:n\geq1\},\qquad S=\mathbb T\setminus\{a_1\}.
$$

The only accumulation point is $0$. It is left-scattered and right-dense. The forward jump is continuous there, with $\sigma(-1)=\sigma(0)=0$, so $\sigma^\nabla(0)=0$. All remaining points of the nabla domain are isolated. The restricted graininess is also delta differentiable at $0$, with derivative zero, because $\mu_{\mathbb T}(a_n)/a_n=h_{n-1}/a_n=O(1/n)$ as $a_n\geq1/n$. Thus the restricted jump is delta differentiable everywhere required as well.

For $n\geq3$ the forward step at $a_n$ in $S$ is $h_{n-1}$. Consequently

$$
(\mu_{\mathbb T}|_S)^{\Delta_S}(a_n)
=\frac{h_{n-2}}{h_{n-1}}-1.
$$

The even and odd subsequences tend to $2$ and $-2/3$, respectively. The derivative fails to be rd-continuous at $0$. Hence the coordinate square is twice delta differentiable but lies outside $A$. Even both differentiability conditions together do not imply product closure.

## Additional comparisons in formal sources

| Source | Material checked | Relation to this draft |
|---|---|---|
| [TimeScales formalization notes](https://github.com/timescales-lean/TimeScales/blob/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2/FORMALIZATION_NOTES.md#L11) and [Taylor.lean](https://github.com/timescales-lean/TimeScales/blob/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2/TimeScales/Taylor.lean) | Source, definitions and proof of compatibility of iterated derivatives | The examples on two intervals and on an interval followed by an isolated maximum are prior observations. The proof reuses the library's first-order product rule and higher-order compatibility lemma. |
| [AFTS registry](https://github.com/timescales-lean/TimeScales/blob/2cf00f4df7d5cc5de6035358990a6fc4d5b1a8c2/notes.yml) | All 11 note entries | [Note 007](https://github.com/John-M-Davis-Baylor/terminal-jump-34/blob/main/paper/initial-data-terminal-jump.tex) also concerns a terminal jump. Its question is uniqueness for second-order initial data. None of the entries lists this closure or multiplier theorem. |
| [PaperLib, RdContinuous.lean](https://github.com/google-deepmind/formal-papers/blob/bad099820035dac0f20e8ee86ef297a3174c1c3e/PaperLib/Analysis/DifferenceEquation/TimeScale/RdContinuous.lean) | Regularity and closure statements in Lean | Includes first-order product closure and failure of rd-continuity for graininess restricted to an interval. The latter warning is closely related to the choice of graininess in our theorem. |
| [Lean errata for Anderson's Hyers–Ulam stability paper](https://github.com/google-deepmind/formal-papers-2010/blob/d8b2ba32c2cf65ed057414222d0583532ec26d05/arxiv/1008.3726/Papers/arxiv_1008_3726/Errata.lean) | Formal counterexample and its description | Truncation changes the regularity of a forcing term at a left-dense point. This is relevant to the endpoint argument. The counterexample is in the formalization. |
| [J. M. Davis, Graininess Ratio and Commutator Algebra on Discrete Time Scales](https://github.com/John-M-Davis-Baylor/graininess-ratio-commutator-lean/blob/main/paper/graininess_ratio_commutator_algebra_lean.tex) | Manuscript source, scope and operator identities | Studies reordering delta and nabla derivatives on discrete scales. The algebra being studied there is an operator algebra. |

## Related articles and remaining full-text checks

| Relevant paper | Scope of check |
|---|---|
| [Ferreira and Torres, Higher-Order Calculus of Variations on Time Scales](https://doi.org/10.1007/978-3-540-69532-5_9) | Abstract. Higher-order Euler–Lagrange equations. Check the hypotheses on the forward jump in the full text. |
| [Ferreira, Malinowska and Torres, Optimality conditions for the calculus of variations with higher-order delta derivatives](https://doi.org/10.1016/j.aml.2010.08.023) | Bibliographic record only. A priority for checking product and restriction lemmas. |
| [Martins and Torres, Necessary Optimality Conditions for Higher-Order Infinite Horizon Variational Problems on Time Scales](https://doi.org/10.1007/s10957-012-0065-y) | Bibliographic record only. Compare successive truncations and hypotheses on the jump operator. |
| [Dryl and Torres, Direct and Inverse Variational Problems on Time Scales](https://doi.org/10.1007/978-3-319-55236-1_12) | Abstract. Survey and potential source of earlier references. |
| [Torres, A Table of Derivatives on Arbitrary Time Scales](https://arxiv.org/abs/1611.08717) | Abstract. A collection of derivative formulas. |
| [Seyyidoglu and Tan, Integral Transformations Between Some Function Spaces on Time Scales](https://arxiv.org/abs/1104.5388) | Abstract. Supremum-norm Banach spaces and integral transformations. |
| [Eckhardt and Teschl, On the connection between the Hilger and Radon–Nikodym derivatives](https://arxiv.org/abs/1102.2511) | Abstract. Measure-theoretic differentiation and delta absolute continuity. |
| G. Filipuk and S. Hilger, Linear graininess time scales and ladder operators of orthogonal polynomials, Results Math. 64 (2013), 13–35 | Bibliographic lead from the Davis manuscript above. Linear graininess gives an affine jump, a sufficient special case of Corollary 3. |

## Search coverage and limits

I searched GitHub-indexed sources and bibliographic records for variants of “closed under multiplication”, “closed under products”, “twice delta”, “higher-order delta derivatives”, “Leibniz”, “graininess”, “forward jump operator”, “rd-continuous” and “IsCrdDelta2”. I also inspected the 11 entries in the AFTS registry and their corresponding note sources.

The [title screen](research/title-screen.tsv) lists the 224 records retained from 113,208 titles in the [arXiv metadata snapshot](https://github.com/Niels-NTG/GDMC2024/tree/951662edd9aab04e70715a0083866cfb2abf06c1/dataset/parsed-books-no-abstract). Files span 2007–2024 with incomplete coverage, particularly in 2024. File years can differ from first submission years. I used a [separate arXiv metadata collection](https://github.com/HeinrichHartmann/arxiv_meta) for selected abstracts.

| Subject files | Records screened | Title matches |
|---|---:|---:|
| math.CA and math.OC | 43,923 | 154 |
| math.DS, math.FA, math.GM and math.NA | 69,285 | 70 |
| Total | 113,208 | 224 |

The filter covered “time scale” and “time-scale”, graininess, jump operators, delta differentiation and derivatives, Hilger, rd-continuity and sigma differentiability. The additional four subjects also included measure chains, non-shifted calculus and time set calculus. False positives remain in the file to document the screen. Only selected records were examined beyond the title. A title search can easily miss a lemma or exercise.

**Limits on priority.** The workspace network policy blocked direct access to scholarly databases and publisher sites. This review does not cover an independent search of MathSciNet, zbMATH, Google Scholar, or current publisher full texts. The most important outstanding comparisons are the printed text around Theorem 1.32 and Exercise 1.36, the higher-order variational papers [0706.3141](https://arxiv.org/abs/0706.3141), [1008.1504](https://arxiv.org/abs/1008.1504) and [1204.3329](https://arxiv.org/abs/1204.3329), and Bourdin's jump-regularity lemmas. Check for necessary and sufficient conditions expressed as preservation of first-order regularity by the forward shift. Compare the derivative domains and the rd-continuity requirements before attributing an equivalent result.
