# Independent review of the expansion errata

24 December 2026 · [Paper numbering and titles](Expansion.md)

I checked the mathematical allegations in `ExpansionErrata.md` against the latest arXiv PDFs for all **35 papers with findings**. I compared journal texts and corrections wherever I could read the relevant passages. I used the register as a list of questions. The reasoning below comes from the papers, direct calculations and the indicated references. No Lean declarations, proof checks or build results serve as evidence.

- **Two historical findings have clear fixes.** The published presentation in [37](#paper-37) imposes the missing relations. The authors of [52](#paper-52) added the endpoint in v3. In [39](#paper-39) the published erratum fixes two formulas, while a separate equality remains false in v1.
- **Two arguments remain unresolved in this review.** The equality in [5](#paper-5) cannot force commutativity. The full positive-characteristic bound in [36](#paper-36) would imply involutivity for every semisimple ordinary Hopf algebra over the field. Neither check supplies a counterexample to the conclusion.
- **Some notes should stay out of a list of errors.** In [31](#paper-31) the author already cautions against the inference in Remark 5.9. In [51](#paper-51), Galindo’s revised proof supplies the comparison behind Reutter’s corollary. In [49](#paper-49) the corollary survives even at the exceptional endpoint.

To reproduce the 12 field calculations in [4](#paper-4) and all 256 pentagon tests in [15](#paper-15), run `python scripts/check_expansion_errata.py` from the repository root. The [script](../../scripts/check_expansion_errata.py) uses only the Python 3.10+ standard library.

## Findings by paper

The paper number links to the calculation. The version links to the arXiv history. **Journal** means I checked the disputed passage in a published text as well. **Manuscript** means a journal record exists but the relevant final passage was unavailable. **Preprint** means I found no later edition. Each verdict applies to the versions identified in its section. A counterexample to a display, a proof step or a boundary case has only that scope.

| Paper | Latest arXiv | Text checked | Verdict |
|---|---|---|---|
| [1 · Natale](#paper-1) | [v1](https://arxiv.org/abs/1110.1686v1) | Journal | Tensor faithfulness does not force centrality. Two endpoint errors. |
| [2 · Burciu](#paper-2) | [v1](https://arxiv.org/abs/1503.04601v1) | Manuscript | Reducible targets and modules fail. The positivity assumptions matter. |
| [4 · Gannon–Schopieray](#paper-4) | [v1](https://arxiv.org/abs/1912.12260v1) | Manuscript | Proposition 1.6 fails for signed elements. The grading proof and several field tables need corrections. |
| [5 · Dong–Schopieray](#paper-5) | [v1](https://arxiv.org/abs/2407.15955v1) | Preprint | The codegree list is false. The commutativity proof has a gap. |
| [7 · Gelaki–Naidu](#paper-7) | [v1](https://arxiv.org/abs/0709.4326v1) | Journal | The lower bound and the product coefficient fail. |
| [10 · Drinfeld–Gelaki–Nikshych–Ostrik](#paper-10) | [v2](https://arxiv.org/abs/0704.0195v2) | Preprint | The membership test fails on sums. It works on simples. |
| [11 · Natale](#paper-11) | [v3](https://arxiv.org/abs/1608.04435v3) | Journal | The operators give a different multiplier in the same cohomology class. |
| [14 · Nikshych–Riepel](#paper-14) | [v2](https://arxiv.org/abs/1309.5026v2) | Manuscript | Transport is reversed. The subgroup in the order-$pq$ proof needs a change. |
| [15 · Davydov–Simmons](#paper-15) | [v2](https://arxiv.org/abs/1704.02401v2) | Journal | Naturality and the pentagon fail. The pointwise sequence survives. |
| [16 · Davydov–Nikshych](#paper-16) | [v1](https://arxiv.org/abs/1202.0061v1) | Journal | Tensorators require care. Three pointed claims fail. |
| [17 · Kong–Runkel](#paper-17) | [v2](https://arxiv.org/abs/0708.1897v2) | Journal | The zero algebra is an exception if admitted. |
| [18 · Galindo](#paper-18) | [v2](https://arxiv.org/abs/0902.1088v2) | Manuscript | One-sided inverses do not suffice. Extension closure affects the induction statement. |
| [21 · McCurdy–Street](#paper-21) | [v4](https://arxiv.org/abs/0904.3449v4) | Journal | A constant pair reset contradicts the realization claim. |
| [22 · Bruguières–Virelizier](#paper-22) | [v2](https://arxiv.org/abs/math/0604180v2) | Journal | Duality gives projectivity separately on each side. |
| [23 · Bruguières–Lack–Virelizier](#paper-23) | [v4](https://arxiv.org/abs/1003.1920v4) | Journal | The stated equalizer condition does not ensure associativity. |
| [24 · Bruguières–Virelizier](#paper-24) | [v2](https://arxiv.org/abs/0812.2443v2) | Journal | The antipode subscript is wrong in the forward formula. |
| [25 · Bruguières–Natale](#paper-25) | [v1](https://arxiv.org/abs/1006.0569v1) | Journal | The theorem needs FP dimension. The grouplike claims need the dual. |
| [26 · Etingof–Gelaki](#paper-26) | [v1](https://arxiv.org/abs/1504.01300v1) | Manuscript | Zero, the weight normalization and both final actions cause failures. |
| [31 · Shimizu](#paper-31) | [v4](https://arxiv.org/abs/1309.4539v4) | Manuscript | The center count is wrong. The pivotal warning is already explicit. |
| [32 · Shimizu](#paper-32) | [v3](https://arxiv.org/abs/1504.01178v3) | Manuscript | The inverse transform needs the dual dimension. |
| [33 · Shimizu](#paper-33) | [v1](https://arxiv.org/abs/1702.02425v1) | Manuscript | For Sweedler’s algebra the integral acts by zero and the Cartan rank is one. |
| [34 · Shimizu](#paper-34) | [v2](https://arxiv.org/abs/1801.02493v2) | Manuscript | The pointwise radical need not be right exact. |
| [36 · Etingof–Gelaki](#paper-36) | [v2](https://arxiv.org/abs/math/9812151v2) | Journal | The cited argument needs scrutiny in positive characteristic. |
| [37 · Etingof–Gelaki](#paper-37) | [v2](https://arxiv.org/abs/math/0109196v2) | Journal | The presentation was fixed. Standard results supply the other inputs. |
| [39 · Schauenburg](#paper-39) | [v1](https://arxiv.org/abs/1502.02906v1) | Mixed | The published erratum corrects two formulas. (5.8) still fails in v1. |
| [40 · Turaev–Vainerman](#paper-40) | [v2](https://arxiv.org/abs/1009.1798v2) | Journal | The vanishing test has the equality reversed. |
| [41 · Etingof–Rowell–Witherspoon](#paper-41) | [v1](https://arxiv.org/abs/math/0703274v1) | Journal | The stronger bound fails for the trivial group. |
| [44 · Natale](#paper-44) | [v2](https://arxiv.org/abs/1506.00250v2) | Manuscript | A literal convention gives incompatible lengths at the unit. |
| [46 · Natale](#paper-46) | [v1](https://arxiv.org/abs/1301.6078v1) | Journal | Two cases are missing from the proofs. Both can be covered. |
| [47 · Bruillard et al.](#paper-47) | [v3](https://arxiv.org/abs/1603.09294v3) | Manuscript | Rank alone does not obstruct extension. The displayed sign fails a hexagon. |
| [48 · Ng–Rowell–Wang–Zhang](#paper-48) | [v3](https://arxiv.org/abs/2002.03570v3) | Journal | The transform needs normalization. The order qualification is nearby. |
| [49 · Schopieray](#paper-49) | [v1](https://arxiv.org/abs/2005.13760v1) | Journal | The proposition misses norm one. The corollary holds. |
| [50 · Ng–Wang–Zhang](#paper-50) | [v3](https://arxiv.org/abs/2007.01366v3) | Journal | The two subscripts must differ. |
| [51 · Reutter](#paper-51) | [v2](https://arxiv.org/abs/1906.09710v2) | Journal | No error in the corollary. The cited argument has a clarification. |
| [52 · Calegari–Morrison–Snyder](#paper-52) | [v3](https://arxiv.org/abs/1004.0665v3) | Journal | The endpoint was missing in print and is fixed in arXiv v3. |

**Edition limits.** I checked all disputed passages against the journal text for 21 papers. For the 11 papers marked **Manuscript**, at least one disputed passage was accessible only in the preprint. In [26](#paper-26) the journal excerpt covered the normalization convention only. For [39](#paper-39) I verified the published correction but could not inspect the original typesetting of (5.8). I found only preprints for [5](#paper-5) and [10](#paper-10).

**Other 17 papers.** I checked the version histories for [3 (v2)](https://arxiv.org/abs/2001.00785v2), [6 (v2)](https://arxiv.org/abs/1603.01568v2), [8 (v2)](https://arxiv.org/abs/2111.09116v2), [9 (v2)](https://arxiv.org/abs/1801.06125v2), [12 (v2)](https://arxiv.org/abs/math/0605530v2), [13 (v2)](https://arxiv.org/abs/0705.0665v2), [19 (v3)](https://arxiv.org/abs/0911.0881v3), [20 (v1)](https://arxiv.org/abs/math/0007196v1), [27 (v1)](https://arxiv.org/abs/1112.3135v1), [28 (v2)](https://arxiv.org/abs/2202.07701v2), [29 (v2)](https://arxiv.org/abs/1511.04639v2), [30 (v1)](https://arxiv.org/abs/2402.10094v1), [35 (v3)](https://arxiv.org/abs/1412.0211v3), [38 (v2)](https://arxiv.org/abs/math/0311199v2), [42 (v4)](https://arxiv.org/abs/0903.4157v4), [43 (v1)](https://arxiv.org/abs/1911.02633v1), [45 (v1)](https://arxiv.org/abs/1704.03523v1). The register gives no alleged error to test in these papers. The model restrictions mentioned for 40, 42 and 52 describe the coverage of the comparison. No independent verdict on whole papers or on the completeness of the formalizations follows.

<a id="paper-1"></a>

## 1. Natale

*Faithful simple objects, orders and gradings of fusion categories*

[arXiv v1](https://arxiv.org/pdf/1110.1686v1#page=6) → [Algebraic & Geometric Topology 13 (2013), pp. 1495–1497](https://msp.org/agt/2013/13-3/agt-v13-n3-p07-p.pdf#page=7). The last sentence of Proposition 3.5 became the last sentence of Proposition 3.3.

**Centrality fails for the paper’s definition of a faithful object.** Put $s=(01)$, $x=(0123)$ and $y=sxs$. In $\operatorname{Rep}(k^{S_4}\# kC_2)$ take one line in each degree $x,y$, exchanged by $s$. The projections onto degrees and this exchange make the module simple. The elements $yx^{-1}=(012)$ and $x$ generate $S_4$. Every degree therefore occurs in a positive word in $x,y$. Each word and its exchanged partner span the free-orbit simple if their degrees differ, or both stabilizer characters if the degree is fixed. This proves tensor generation.

Let $A$ consist of functions constant on the sets $\langle yx^{-1}\rangle t$. Since $\Delta f(u,v)=f(uv)$, this is a right coideal subalgebra. Its functions are scalar on the two lines, and $V\otimes V^*$ is supported in $\langle yx^{-1}\rangle$, giving $A\subseteq RZ(\pi)$ directly. The function $f(t)=[t(0)=3]$ lies in $A$ but $f((03))\ne f(s(03)s)$. Thus $A$ is noncentral. If “faithful” here means an injective algebra representation, scalar action immediately gives centrality. For a Hopf subalgebra the coproduct propagates scalar action through all powers. If $[V]$ commutes with $[V^*]$, every $Y\otimes Y^*$ for simple $Y$ occurs inside some $(V\otimes V^*)^{\otimes n}$, giving the adjoint-subcategory argument in the register.

**Both endpoint objections are valid.** [Corollaries 4.3 and 4.4(ii), p. 1501](https://msp.org/agt/2013/13-3/agt-v13-n3-p07-p.pdf#page=13) retain the same wording. Definition 3.1 itself says nonnegative, which would give every object order zero. The next sentence makes the intended *positive* minimum clear. Then the unit has order one, and $\mathrm{Vec}$ has a self-dual simple and FP dimension $1=p^0$. Even $\mathrm{Vec}_{C_3}$ refutes the unrestricted parity clause. A nonunit self-dual simple has order two, so the prime-order argument applies. The prime-power induction must start at exponent zero.

<a id="paper-2"></a>

## 2. Burciu

*On an analogue of a Brauer theorem for fusion categories*

[arXiv v1](https://arxiv.org/abs/1503.04601) is the only posted revision. The [2016 journal article](https://doi.org/10.1007/s00605-016-0881-5) provided only a subscription preview. The following verdicts apply to v1.

**[Theorem 3.9, pp. 5–6](https://arxiv.org/pdf/1503.04601v1#page=5) overstates its proof.** In $\mathrm{Vec}$ the unit has only the FP character in its kernel and no power contains $\mathbf1^{\oplus2}$. The proof explicitly takes $Y$ simple. For the corrected statement, interpolate the spectral projector for $\mathrm{FPdim}(X)$ as a polynomial in $[X]$. The trivial-kernel assumption isolates the FP idempotent, whose simple-basis coefficients are all positive. Thus every simple occurs in some power, and repetitions in a direct sum supply arbitrary multiplicities.

**[Theorem 5.11, p. 13](https://arxiv.org/pdf/1503.04601v1#page=13) fails for reducible modules.** For the regular module of $k^{C_2}$ multiplication by its class has the two-by-two all-ones matrix, of period one. The action is injective, hence its Hopf image and maximal central Hopf subalgebra both have dimension two. Only constants act by scalars on the module. For a simple generator the universal grading is generated by its degree. Return lengths are multiples of that degree’s order, and conversely the period grades the simples by path length from the unit.

**[(6.1) and Corollary 6.3, p. 14](https://arxiv.org/pdf/1503.04601v1#page=14) need distinct qualifications.** With the unit, the double braiding is trivial but $s_{1,Y}=\dim Y$. This forces the chosen ribbon dimensions to equal FP dimensions for the asserted equivalence. Conversely with positive dimensions the trace is a positively weighted sum of twist ratios of modulus one, and attaining the positive maximum forces all ratios to be one.

For the corollary take the Yang–Lee conjugate with $X^2=1+X$, $\phi=(1+\sqrt5)/2$, $d_X=-1/\phi$. Its two unital fusion characters take $X$ to $-1/\phi$ and $\phi$. Thus $s_X(X)=\phi$, and the noninvertible $X$ passes the absolute-value test. Positivity suffices here **in the surrounding modular setting with a simple generator**. A sign change of spherical pivot does not change absolute values. Mere braidedness as in the isolated wording would also fail in symmetric $\operatorname{Rep}(S_3)$ with the standard simple generator, where every column passes. If reducible generators are intended, even in the positive modular semion category the generator $1\oplus g$ has $s_g(1\oplus g)=1-1=0$ although $g$ is invertible.

**[Proposition 6.7, (6.8), p. 15](https://arxiv.org/pdf/1503.04601v1#page=15) fails even for a commutative ring.** Interpret the kernel using linear characters and the FP value, as in §§3–4. Invertible central objects occurring in $I(1)$ have underlying object $\mathbf1$ by adjunction. Their half-braidings give multiplicative phases on simples. The associated characters are $Y\mapsto\lambda_Y\dim Y$, evaluating on $\sum YY^*$ to $\dim\mathcal C$. The FP character evaluates to $\mathrm{FPdim}(\mathcal C)$, different for Yang–Lee, whose fusion rule also rules out changing the pivot. Conversely equality of global dimensions forces $|\dim Y|=\mathrm{FPdim}(Y)$ term by term. Every linear character attaining the FP sum then has these same absolute values. Equality in the triangle inequality on every fusion product makes its ratio to the dimension character a multiplicative phase, as required.

There is a second issue with a general reading of the proof. The map induced by forgetting from the center lands in the center of the fusion algebra, so it cannot be surjective for $\mathrm{Vec}_{S_3}$. The argument about irreducible restrictions on p. 15 needs the commutativity or linear-character qualification.

<a id="paper-4"></a>

## 4. Gannon–Schopieray

*Algebraic number fields generated by Frobenius-Perron dimensions in fusion rings*

[arXiv v1](https://arxiv.org/pdf/1912.12260v1) · [2024 journal article under a shorter title](https://doi.org/10.4310/CNTP.241202233757). I could verify the publication record but could not inspect that edition. All textual verdicts below concern v1.

**Propositions 1.6–1.7, p. 10. A false statement for signed elements, then a choice of meaning.** Section 0.1 defines a ring over $\mathbb Z$. Lemma 1.1 explicitly assumes nonnegative coefficients. In $\mathrm{Fib}\boxtimes\mathrm{Vec}_{C_2}$ take the difference of the two simples of dimension $\varphi=(1+\sqrt5)/2$. It belongs to (11) for $K=\mathbb Q$ but cannot be in the span of the rational-dimensional basis elements. This disproves 1.6 as a statement about a **fusion** subring. Use the span of the selected basis elements instead. In 1.7, if “summand” means a positive decomposition, apply the lemma to the power containing each basis vector. This suffices. If a positive coefficient in a signed power suffices, $x=\tau(g-1)$, with $\tau$ Fibonacci and $g$ of order two, has FP value zero. Its second and third powers have positive coefficients on the two different copies of the Fibonacci basis, so that reading fails.

**Propositions 1.8–1.9, p. 11. Repairable proof.** The quadratic involution sends $1+\sqrt2$ to $1-\sqrt2$. It negates only the trace-zero line. Here $d_i^2\in K_0$, so each ratio $\sigma(d_i)/d_i$ is a sign. Applying $\sigma$ to $d_i d_j=\sum N_{ij}^k d_k$ and using positivity forces every occurring sign to be the product of the two input signs. These characters form a subgroup of the dual Galois group with trivial annihilator since the $d_i$ generate $K_1$. This gives the full grading and the cyclic and odd-order deductions.

**Figures 1–2, pp. 3–4 and §§4.2–4.4, pp. 20–25. Confirmed discrepancies.** Use $Q_m=\mathbb Q(\zeta_m+\zeta_m^{-1})$, $\kappa=k+h^\vee$. In order, $K_0,K_1,L$ come from the global FP dimension, the individual FP dimensions and all normalized columns of the modular matrix.

| Test | Independent result |
|---|---|
| $C_2$, level 2 | The six dimensions are $1,1,2,2,\sqrt5,\sqrt5$. Their squares sum to 20. Thus $K_0=\mathbb Q$, $K_1=L=Q_{10}$. Figure 1 misses this exception. |
| Odd $D_n$ and $E_6$ | The two real-field formulas just after Proposition 4.7 contradict the paper's own argument on p. 24. A dual pair of distinct spinors or minuscule weights gives conjugate, unequal rows at every positive level. Positive vacuum entries leave a nonreal quotient. The ranges for the **full** fields are justified below. |
| $4\mid n$, $D_n$, even $k\ge4$ | Equation (47) gives $2\sum_{j=0}^{n-1}\cos(2\pi(j+1/2)/\kappa)=\sin(2n\pi/\kappa)/\sin(\pi/\kappa)>0$. Power $1+\kappa$ negates it and fixes $Q_\kappa$. The spinor vacuum product (33) is fixed since $\sum_{j=1}^{n-1}j$ is even. The other fundamental vacuum values are also fixed. Thus $K_1=Q_\kappa$ whereas $L=Q_{2\kappa}$, as the proof itself indicates. The degrees at $(4,4)$ are $2,2,4$. |
| $E_6$, levels 2 and 3 | The pointwise stabilizers of the 9 and 20 normalized columns are respectively $\{1,13\}$ modulo 42 and $\{1,19\}$ modulo 45. This gives degrees 6 and 12 for $L$, half the full cyclotomic degrees. The weight $\Lambda_1+\Lambda_2$ in the paper's numbering costs $1+2=3$ levels. At level 3 the proof also assumes $K_1=Q_{15}$ despite the exception on p. 21. |
| $G_2$, level 4 | Equation (34) gives $2+\sqrt6$. Modulo 24, precisely $\{\pm1,\pm5\}$ fix the vacuum and only $\{\pm1\}$ fix all nine columns. Thus $K_0=K_1=\mathbb Q(\sqrt6)$ and $L=Q_{24}$. |
| $E_8$, level 2 | Equation (38) at $\kappa=32$ gives $\sqrt2$. The other two dimensions are 1, so $K_0=\mathbb Q$ while $K_1=L=\mathbb Q(\sqrt2)$. |
| §4.3 and Figure 2 | $\phi(60)=16$ disproves the cutoff 54. The table actually includes order 60. For $C_n$ with $k=6-n\ge2$ and $n\ge2$ the order is 14, and all three cases have degree 3. For $E_7$ level 2 the global field is $Q_5$. Delete the duplicate $Q_8$ entry. The individual dimensions generate $\mathbb Q(\sqrt2,\sqrt5)$. Move $G_2$ level 4 and $E_8$ level 2 as above and include $C_2$ level 2 in the rational row. |

**Why the full fields occur.** For $D_n$, $k>2$, the vector dimension $1+[2n-1]_\kappa$ gives $Q_\kappa$ by Lemma 4.6, where $[a]_b=\sin(a\pi/b)/\sin(\pi/b)$. For odd $n$, (46) at the spinor column gives a nonzero product of $2\cos((j+1/2)\pi/\kappa)$ for $0\le j<n$. Up to complex conjugation, a fixing power must be $1+t\kappa$ modulo $4\kappa$. For $t=2$ the product changes sign. For odd $t$ its absolute value becomes a product of sines, strictly smaller by pairing index $j$ with $n-1-j$ since $2n<\kappa$. This gives the entire real subfield, then nonreality gives $\mathbb Q(\zeta_{4\kappa})$.

For $E_6$, $k\ge4$, (36) gives $Q_\kappa$. Indeed for $\kappa=16,17,18$ the term $[17]_\kappa$ is respectively $-1,0,1$, and $[9]_\kappa$ generates. For larger $\kappa$ both quantum integers are positive basis dimensions in the $A_1$ model, so Lemma 1.1 applies. The non-self-dual neutral weight $\Lambda_1+\Lambda_2$ now gives a nonreal value in $\mathbb Q(\zeta_\kappa)$. The minuscule row has a nonzero entry on a column of nonzero charge modulo 3, since otherwise the order-three simple current would fix the row, contrary to the affine diagram rotation. The character phase on p. 24 then gives $\zeta_{3\kappa}$ up to a power prime to 3 and a factor in $\mathbb Q(\zeta_\kappa)$. Thus $L=\mathbb Q(\zeta_{3\kappa})$.

**Reproducible finite checks.** [The accompanying Python script](../../scripts/check_expansion_errata.py) uses (41). A cyclotomic power $u$ replaces $\mu+\rho$ by $u(\mu+\rho)$, folded by affine Weyl reflections. The resulting columns are distinct by invertibility of $S$. A power fixes $K_1$ exactly when it fixes the vacuum column and fixes $L$ exactly when it fixes every column. For $K_0$ the script compares the squared Weyl denominator $\prod_{\alpha>0}(2-\zeta^{h_\alpha}-\zeta^{-h_\alpha})$ modulo the cyclotomic polynomial. Here $h_\alpha=d(\rho,\alpha)$, the order is $d\kappa$, and $d$ clears weight pairings. The inverse global dimension differs from this product by a rational factor. This checks the listed cases without floating-point recognition.

<a id="paper-5"></a>

## 5. Dong–Schopieray

*Near-integral fusion*

[arXiv v1](https://arxiv.org/pdf/2407.15955v1) · [Author’s publication list](https://aschopieray.com/research/). I found no newer text.

**Corollary 3.5, p. 14. False even as a set.** Take the Ising ring in basis $1,g,\rho$ with $g^2=1$, $g\rho=\rho$, $\rho^2=1+g$. Both complement characters have codegree 2. The non-Perron character extends to $(1,-1,0)$, still of codegree 2 by summing squared absolute values. The two remaining rows $(1,1,\pm\sqrt2)$ give 4. The printed numerical exclusion leaves only 4. Proposition 3.4 instead removes a single representation and keeps every other representation's codegree.

**Proposition 4.4, pp. 18–19. The equality criterion after (25) is unsupported.** Set $m_\varphi=\dim\varphi$ and $g_\varphi=N/f_\varphi$. [Ostrik, Proposition 2.10 and Theorem 2.13](https://arxiv.org/pdf/1309.4822#page=5) give $\sum m_\varphi g_\varphi=N$ and $[I(1):A_\varphi]=m_\varphi$. Since the Perron term contributes 1, (23) is identically $kN$, whatever the multiplicities. The unweighted sum in (21) is bounded **above** by $N$. Its deficit is $\sum(m_\varphi-1)g_\varphi$. Nothing in (22)–(25) forces this to vanish.

For a numerical check take the complement ring $\mathbb Z S_3$. Its irreducible degrees are $1,1,2$ and $g_\varphi=1,1,2$, so the sums are 6 and 4. This tests the inference only. It supplies no near-integral category of irrational global dimension. The same issue affects the printed calculation for pointed complements.

**The pointed case has a separate proof.** When the complement is $\mathbb Z G$, a nontrivial irreducible of degree $m$ has codegree $|G|/m$. Its central summand forgets to an object of dimension $2m+kmd_+$ with exactly $m$ copies of the unit. Irrationality forces $m$ further invertible constituents counted with multiplicity. Yet each nonidentity invertible occurs only once in $F(I(1))=\bigoplus_X X\otimes X^*$, from $\rho\otimes\rho^*$. Since this central summand occurs $m$ times in $I(1)$, one has $m=1$. Compare [Schopieray, Proposition 3.4 and Note 3.5](https://arxiv.org/pdf/2208.07319#page=13). The multiplicity-one step need not hold for a general complement. I found no counterexample to the proposition under its actual hypotheses.

<a id="paper-7"></a>

## 7. Gelaki–Naidu

*Some properties of group-theoretical categories*

[arXiv v1](https://arxiv.org/abs/0709.4326) and [Journal of Algebra 322 (2009), pp. 2635, 2638–2639](https://www.sciencedirect.com/science/article/pii/S0021869309004165) agree on the relevant hypotheses and formulas.

**[Proposition 3.5](https://arxiv.org/pdf/0709.4326v1#page=5) fails in one direction.** Definition 3.3 requires equality of support for whole components. With $H=\mathrm{Stab}_{S_3}(0)$, both $(01)^2$ and $(01)(02)$ are products of two elements outside $H$, landing respectively inside and outside $H$. Hence $\mathrm{Vec}_{S_3}$ passes that test for the rank-two based ring $x^2=1+x$. The ring is its own adjoint, whereas each simple line times its dual is the unit. This refutes the necessity and lower bound. The upper bound follows by support inclusion. The application to actual group-theoretical bimodules in Corollary 4.3 has extra structure. Each simple has full double-coset support, and balancing identifies summands indexed by $(u,v)$ along the free action $(u,v)\mapsto(uh,h^{-1}v)$ by isomorphisms. Each orbit therefore contributes a nonzero summand. This gives the stronger support condition needed there.

**[Theorem 5.2, (5)–(7)](https://arxiv.org/pdf/0709.4326v1#page=9) has an incorrect coefficient.** For $G=\langle x,h\rangle=C_2^2$, $H=\langle h\rangle$, $\psi=1$, take the normalized cochain $j(x,h)=2$ and $1$ elsewhere. With $\omega=\delta j$, the values at $(h,h,x),(h,hx,h),(x,h,h)$ are respectively $1,1/2,1/2$. Thus $\psi^x(h,h)=1$ in §5.1. At $g_1=g_2=x$, $k=1$, (5) reduces to $\omega(x,h,h)=1/2$. Its coboundary at $(h,h)$ is $1/4$, contradicting (6), and (7) with trivializations one is not a character.

One can check the proposed repair directly in the notation of §5.1. Use $T_x(h)=r_{x,a}^{-1}l_{h,x}$ with $a=x^{-1}hx$ in place of (2), and put $u=xy$, $b=y^{-1}ay$, $b'=k^{-1}bk$. Moving $a$ across the balanced product gives the coefficient $\omega(h,x,y)\omega(x,y,b)/\omega(x,a,y)$ multiplying $T_x(h)T_y(a)$. Moving from the $u$ fiber to $uk$ by right translation gives the further factor
$\omega(h,u,k)\omega(u,k,b')\psi(b,k)/(\omega(u,b,k)\psi(k,b'))$
by commuting the left action with $r_{u,k}$ and composing the two right translations. To return to (2), $\rho_x(h)=T_x(h)\psi(a,a^{-1})/\omega(x,a,a^{-1})$. This explains why the extension description can survive the failed formula.

<a id="paper-10"></a>

## 10. Drinfeld–Gelaki–Nikshych–Ostrik

*Group-theoretical properties of nilpotent modular categories*

[arXiv v2, Theorems 6.10 and 6.12, pp. 20–21](https://arxiv.org/pdf/0704.0195v2#page=20). I found no later edition of this paper.

**Equation (24) is false for arbitrary objects.** In the symmetric category $\mathrm{Vec}_{C_2\times C_3}$ take $p=2$ and $X=1\oplus g$ for $g$ of order three. Every positive power contains the unit, but $X$ lies outside the $2$-factor. This is an actual assertion in the proof and is invoked again in Theorem 6.12.

The test works on **simples** in a prime-power factorization. For a simple in a $p$-factor, its fusion graph in its generated subcategory is strongly connected by rigidity and tensor generation. Its period grades that subcategory cyclically, so divides its $p$-power dimension. All sufficiently large multiples of the period are return lengths, including large $p$-powers. Conversely any nonunit component in a $q$-factor generates a nontrivial nilpotent subcategory with nontrivial universal grading. The component generates its grading group, a $q$-group, so each return length is divisible by $q$. Thus testing constituents separately recovers the factors and their uniqueness.

<a id="paper-11"></a>

## 11. Natale

*On the Equivalence of Module Categories over a Group-Theoretical Fusion Category*

[arXiv v3](https://arxiv.org/pdf/1608.04435v3#page=6) and [SIGMA 13 (2017), 042, p. 6](https://sigma-journal.com/2017/042/sigma17-042.pdf#page=6) have identical text on this page.

**Lemma 3.3 gives the wrong multiplier for its chosen operators.** Write $x'=g^{-1}xg$, $y'=g^{-1}yg$. Commuting $L_x$ past $R_{y'}^{-1}$ and using (3.3)–(3.5) gives the multiplier of $R_{x'}^{-1}L_x$ directly,

$$
c_g(x,y)=\frac{\psi(x,y)\,\omega(x,y,g)\,\omega(g,x',y')}{\xi(x',y')\,\omega(x,g,y')}.
$$

The inverse in the proof is that of a map **out of** $B_g$, so its scalar uses $\omega(g,x',x'^{-1})$. The printed $u_g$ uses $xg$ in the first slot. For $G=H=L=C_3$, $g=1$, $\psi=\xi$ with the sole negative sign at $(a,a)$, $\omega=d\psi$, the regular bimodule has $\pi(x)=1$ on $B_1$. Yet $u_1(a)=u_1(a^2)=-1$, so $du_1(a,a)=-1$. The other factors cancel. The ratio of printed to corrected multipliers is the coboundary of $\omega(xg,x',x'^{-1})/\omega(g,x',x'^{-1})$. Indeed $c_g$ is exactly the transport of $\xi^{-1}\psi^g\Omega_g$ in (1.2), so Lemma 3.5 and the equivalence test retain the correct class.

<a id="paper-14"></a>

## 14. Nikshych–Riepel

*Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories*

[arXiv v2](https://arxiv.org/abs/1309.5026). I located the [2014 journal article](https://www.sciencedirect.com/science/article/pii/S0021869314002373), but could not verify its two disputed passages. The following applies to v2.

**[Proposition 7.12, (33), p. 13](https://arxiv.org/pdf/1309.5026v2#page=13) reverses transport under [(12), p. 8](https://arxiv.org/pdf/1309.5026v2#page=8).** Acting on the left by a representation supported at the identity gives copies of each underlying module object. Thus every degree in the transported right action must fix the base point on the right, so lies in $L_2$. In $G=C_2^2$ the subgroup $\{((a,b),(b,c))\}$ projects onto both factors and $\mu(v,w)=(-1)^{a_vc_w}$ pairs its two stabilizer lines perfectly. It passes Proposition 5.2. Here $L_1=\langle(1,0)\rangle$ and $L_2=\langle(0,1)\rangle$. The claimed image contains degree $(1,0)$, impossible. For the inverse image the same test is on the left. On the stabilizer the module structure from Lemma 5.1 cancels the inverse half-braiding exactly for $\gamma(h,g)=\mu(g,h)/\mu(h,g)$, which gives the stated Lagrangian with $L_1$. Remark 6.3 also explicitly uses the inverse.

**[Lemma 10.2, pp. 17–18](https://arxiv.org/pdf/1309.5026v2#page=17) has a repairable proof error.** In $G^{\mathrm{op}}$, conjugation by $y^{-1}$ acts on $x$ as conjugation by $y$ in $G$. Thus the displayed generator has determinant $a^2$ on the two $q$-axes. For odd $p$ and $a$ of order $p$, the invariant part of $H^2(C_q^2,k^\times)\simeq C_q$ is zero. Restrictions must be invariant. Taking $(y,y)$ gives determinant one, so all alternating classes extend by the coprime semidirect-product calculation. The swap negates the alternating class and the inverse cocycle negates it again. Corollary 5.6 therefore applies. The $q-1$ nonzero classes fall into orbits of size $p$ under conjugation by the ambient group, giving the required $(q-1)/p$ elements outside the stabilizer.

<a id="paper-15"></a>

## 15. Davydov–Simmons

*Third Cohomology and Fusion Categories*

[Homology, Homotopy and Applications 20 (February 2018), pp. 293, 296, 300](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805806119270367234-1805806119270367234-92018f1fee2deb94008d0d263968cf9d.pdf#page=19) · [arXiv v2 (June 2018)](https://arxiv.org/pdf/1704.02401v2). The later preprint changes both end terms of the displayed exact sequence. The naturality problem remains.

**Example B.1.3 and Remark 3.3.2. False natural identification.** Write $D$ for the embedded abelian group and $H(D)=\ker(1+\tau)/\operatorname{im}(1-\tau)$ on $D\otimes D$. For $D=C_4$ transposition is the identity and $H(D)$ is generated by $2(1\otimes1)$. The proposed $2\mapsto2\otimes2$ is zero. More intrinsically, on $C_2\hookrightarrow C_4$ the functor $H$ gives zero whereas two-torsion gives an injection. On $C_4\twoheadrightarrow C_2$ it again gives zero whereas reduction modulo doubles gives an isomorphism. No change of generators fixes either discrepancy.

**Lemma 3.4.6 and Theorem 3.4.7. The functor claim fails. The group orders and pointwise exactness survive.** For $D=C_n$, identify an extension of $\widehat D$ by $D$ by the element $n\widetilde 1\in D$. For even $n$ a Lagrangian extension realizes exactly the even parameters, so the cokernel is $C_2$ (Remark 3.4.5). Under $C_4\to C_2$ one pulls back along the dual inclusion, lifting the new generator to $2\widetilde 1$, then reduces the kernel. Its double is the original parameter modulo two. Thus the map on cokernels is nonzero, contradicting Lemma 3.4.6. The journal's Lemma 3.18 uses two-torsion instead, also zero on this reduction.

The natural cokernel is $D/2D$. One can evaluate a self-dual extension on every $\chi\in\widehat D[2]$ by pulling back along $1\mapsto\chi$ from $C_2$ and pushing out by $\chi$ to $C_2$. The diagonal of the resulting symmetric pairing is additive in characteristic two. On cyclic summands it reads off the parameter modulo two. The mixed terms are realized by the hyperbolic extensions of §3.4. For the kernel, (18) and Example B.1.4 give quadratic forms on $\widehat D$ modulo diagonals of bilinear forms. Like $H(D)$ this additive functor vanishes on odd groups, gives $C_2$ on each cyclic 2-group, and kills proper cyclic inclusions and reductions between different such orders. These checks determine the functor by decomposition into cyclic summands. Thus the natural sequence has the form

$$
0\longrightarrow H(D)\longrightarrow\mathrm{Lex}(D)
\longrightarrow\mathrm{Ext}^1(\widehat D,D)^\tau
\longrightarrow D/2D\longrightarrow0.
$$

The journal's Theorem 3.19 uses $D/2D$ on the left and $D[2]$ on the right. The later v2 uses $H(D)$ twice. All three candidate end groups are abstractly isomorphic for each fixed $D$.

**Theorem A.1.4 (24), journal Theorem A.4 (22). The displayed function really does fail the pentagon.** Put $B=C_2^2$ with basis $x,y$, use pairs in $B^2$, and let $c_0(a,b)=(-1)^{a_2\cdot b_1}$. Gauge by $j=-1$ only on $((x,0),(0,x))$. This gives $\omega=\delta j$ and $c=c_0j/j^{\mathrm{op}}$. A gauge change preserves both hexagons and the pentagon, and restricts trivially to the kernel. Use $\eta=1$ and section $(a,0)$ except $(x+y,x)$ above $x+y$. Substitution at $(x,x,y,y)$ gives $(1,1)$ on the two-factor side and $(1,-1,1)$ on the three-factor side. All scalars are signs, so reversing the associator cannot explain this failure. The [finite check](../../scripts/check_expansion_errata.py) finds 32 failures among 256 inputs and zero with the proposed repair.

For a general check of that repair use forward associator $\omega$ and kernel multiplication $\delta\eta=\omega^{-1}$. Write $s_x=s(x)$, $u=s_x+s_y-s_{x+y}$, and define $v,w,t$ by the same rule on $(y,z),(x+y,z),(x,y+z)$ respectively. Put $r=s_{x+y+z}$. In the free module functor choose identifications on translates of the section and product bases downstairs so its tensorator $J$ has $J(s_x,u)=J(s_x,s_y)=1$ for kernel elements $u$, and $J(u,v)=\eta(u,v)^{-1}$. Moving a kernel element across $a$ gives $J(u,a)=c(a,u)J(a,u)$ for the inverse-crossing convention. Coherence on triples containing a kernel entry yields

$$
J(s_{x+y}+u,s_z)=
\frac{c(r+w,u)}{c(s_{x+y},u)\omega(u,s_{x+y},s_z)\omega(r,w,u)\eta(w,u)},
\qquad
J(s_x,s_{y+z}+v)=\frac{\omega(s_x,s_{y+z},v)}{\omega(r,t,v)\eta(t,v)} .
$$

The quotient associator is $\omega(s_x,s_y,s_z)$ times the first expression divided by the second. This recovers both reassociations at $r$ and the denominator placement in the register. The other module convention replaces $c(a,u)$ throughout by $c(u,a)^{-1}$.

<a id="paper-16"></a>

## 16. Davydov–Nikshych

*The Picard crossed module of a braided tensor category*

[arXiv v1](https://arxiv.org/pdf/1202.0061v1) · [Algebra & Number Theory 7 (2013)](https://msp.org/ant/2013/7-6/ant-v7-n6-p04-p.pdf). The journal retains the three pointed statements. The final inference in the proof of Proposition 5.18 is on p. 1402.

**(23), Lemma 4.4 and (58), pp. 1374–1376, 1387–1388. A coherence qualification.** The text specifies module functor constraints but leaves the tensorators implicit. In the regular module, evaluate the two induction functors at the unit, identifying module endofunctors with right multiplications. For the ordinary left-action tensorators the comparison on $X,Y$ uses the two ways of reversing $X,Y$, namely $c_{X,Y}$ and $c_{Y,X}^{-1}$, up to reversing both arrows. Their ratio is monodromy. A monoidal identification therefore amounts to a natural automorphism satisfying $\theta_{X\otimes Y}=c_{Y,X}c_{X,Y}(\theta_X\otimes\theta_Y)$, after inversion if necessary. This is precisely balancing.

Since the induction functors for an invertible module are equivalences, the same discrepancy can be transported back to the source. Using the tensorator induced by the right action in (16)–(17) accounts for the two crossings. The issue is real for the unmodified comparison. Equation (23) alone does not force that choice.

**Corollary 5.6, p. 1394. Uniqueness is false.** Put $q(x,y)=(-1)^{xy}$ on $C_2^2$, $B=\langle d=(1,1)\rangle$ and $\beta(d,d)=-1$. This is a nondegenerate bicharacter on $B$ with the required diagonal. Both identity and swap preserve $q$, fix $B$, act trivially modulo $B$ and pass the third test. In Remark 5.7 choose $a=(1,0)$ and $b=d$. The required value is $-1$, selecting the swap. Nondegeneracy makes the strengthened test unique.

**Example 5.16(iii), p. 1399. The two branches are interchanged.** For $A=C_2$ with the nontrivial sign, both homomorphisms $\widehat A\to A$ pass Proposition 5.11, giving two elements where the direct-summand branch predicts one. For $A=C_4$, $q(a)=(-1)^a$, the generator must map to $t$ with $i^t=(-1)^t$, hence $t=0$. The other branch predicts two. In general the bicharacter $b(x,y)=\langle x,f(y)\rangle$ satisfies $b(x,x)=b(q,x)$ and is skew by polarization. Its off-diagonal entries on cyclic generators are free as for alternating forms. If $q$ is twice an element, all its coordinates can be taken even and these equations uniquely determine every diagonal sign. Otherwise choose $q$ itself as a direct $C_2$ summand. Only its own diagonal sign is free, giving the extra $C_2$.

**Proposition 5.18 and (88), pp. 1401–1402. False.** Use coordinates over $\mathbb F_3$ with $q(x,y)=\zeta^{x^2}$ and standard character pairing. Then $\widetilde\sigma(x,y)=(2x,0)$ and $R=0\times C_3$. For $f(u,v)=(v,v-u)$ the evaluation exponent is $uv+v(v-u)=v^2$, and $1-\widetilde\sigma f$ is an invertible shear. By (86) the boundary sends $(x,y)$ to $(x,y+2x)$. It supplies every shear by taking powers. The reflection $(x,y)\mapsto(-x,y)$ is also a boundary, using $f(u,v)=(u,0)$. These generate every isometry fixing $R$ pointwise. Thus the cokernel acts faithfully on $R$ although $\operatorname{Hom}(A/R,R)\cong C_3$. The last inference in both versions about the image of $f$ fails since $f(0,1)=(1,1)$.

More generally, in a split $A=M\oplus R$ with $M$ metric of odd order, put $b=\widetilde\sigma_M$. Lift a metric isometry $g$ by $(1-g)b^{-1}$ on $\widehat M$, zero elsewhere. For a shear $h:M\to R$, take $f(u,v)=(Lv,-hb^{-1}u+\tfrac12 L^*bLv)$, where $L=b^{-1}h^*$ and the half is on the odd-order image. The cross terms cancel in evaluation and $\langle v,\tfrac12 L^*bLv\rangle=q(Lv)$. This gives the claimed boundary by (86).

<a id="paper-17"></a>

## 17. Kong–Runkel

*Morita classes of algebras in modular tensor categories*

[arXiv v2, p. 9](https://arxiv.org/pdf/0708.1897v2#page=9) and [Advances in Mathematics 219 (2008), p. 1556](https://www.sciencedirect.com/science/article/pii/S0001870808001928), Proposition 2.7(i), (2.11).

**A genuine endpoint if the zero algebra is allowed.** The unit and multiplication equations in §1 permit the zero object. Its unique endomorphism is its identity, so its trace pairing $0\to0^\vee$ is invertible. The full center is a subobject of $(0\boxtimes1)\otimes R=0$. Formula (2.11) still gives $d=\dim\operatorname{End}_{A|A}(A)$, which is zero here. For $A\ne0$ the identity is nonzero and the printed argument works. The simple-algebra theorem is unaffected.

<a id="paper-18"></a>

## 18. Galindo

*Clifford theory for tensor categories*

[arXiv v2](https://arxiv.org/abs/0902.1088) is marked “Final version.” I could inspect the [2011 journal record](https://doi.org/10.1112/jlms/jdq064) but could not compare the typeset text.

**[Lemma 3.1, p. 10](https://arxiv.org/pdf/0902.1088v2#page=10) fails under the paper’s axioms.** Page 1 requires exact bilinear tensor product and scalar endomorphisms of the unit, with no rigidity requirement. Finite-dimensional spaces graded by the bicyclic monoid $pq=1$ satisfy these conditions. Grade again by parity of word length. For any object $V$ the factorization $V\simeq k_p\otimes(k_q\otimes V)$ realizes an odd first degree, and $1\otimes V$ an even one. Thus Definition 1.3 holds. Every monoid element has normal form $q^ip^j$. Acting by shifts on the nonnegative integers, with $q$ the forward shift and $p$ the backward shift fixing zero, shows that this map is bijective only for $i=j=0$. An invertible graded object must be a line in a unit degree. The proof obtains only a one-sided factorization. This is enough for the object-level factorization in induction, and does not by itself supply inverse equivalences by tensoring with that line.

**[Definitions 1.1, 2.6 and §4, pp. 13–14](https://arxiv.org/pdf/0902.1088v2#page=13) have a consequential ambiguity.** With the customary extension-closed meaning of Serre, the sum defined just after Corollary 4.3 need not be Serre. There is even a counterexample to Theorem 1.5(2) with that meaning and the printed sum.

Let $\mathrm{Vec}_{\mathbb Z}$ act by parity on finite-dimensional representations of the quiver $1\rightleftarrows2$ with every length-two path zero, swapping vertices and arrows in odd degree. This is a biexact action by sums of equivalences, with infinite grading group outside the finite setting of Remark 1.2. A nonzero stable Serre subcategory contains a simple, hence both simples, hence every object by finite length. Take $\mathcal N$ generated by the first simple. Its translates are the two single-vertex categories, equivalent as $\mathrm{Vec}$-modules. The stabilizer of its equivalence class is all of $\mathbb Z$. Their sum by the paper’s subquotient rule is just the semisimple objects. It misses the representation with one arrow the identity and the reverse arrow zero. Induction from the entire group returns that semisimple category and cannot recover the original one. With closure only under sums and subquotients the original category already fails simplicity. The example distinguishes the two readings and leaves the semisimple case untouched.

<a id="paper-21"></a>

## 21. McCurdy–Street

*What Separable Frobenius Monoidal Functors Preserve*

[Journal, pp. 44–45](https://cahierstgdc.com/wp-content/uploads/2016/05/McCURDY-STREET.pdf#page=16) and [later arXiv v4, pp. 11–12](https://arxiv.org/pdf/0904.3449v4#page=11).

**Proposition 3.8 — false in both texts.** In sets put $\nabla=y=y'$ equal to the constant pair $(0,0)$ on $\{0,1\}^2$. The map is idempotent. Either order of the two adjacent operations on triples resets all three coordinates, proving both braid equations and (2.1)–(2.6). All idempotents split in sets. Yet for a Frobenius monoidal functor to sets, insert the tensor unit in the middle of each mixed law in §2. One law gives $\pi_1\psi_{A,B}\phi_{A,B}=\pi_1$ by the opmonoidal counit law, the other gives the second projection. Thus $\psi\phi=1$, and separability gives $\phi\psi=1$. Conjugating an invertible operator must produce a bijection. The constant pair is not one.

<a id="paper-22"></a>

## 22. Bruguières–Virelizier

*Hopf monads*

[arXiv v2, §9.2 and Theorem 9.4](https://arxiv.org/pdf/math/0604180v2#page=46) and [journal, §9.1 and Theorem 9.1, p. 732](https://imag.umontpellier.fr/~bruguieres/docs/Hopf-monads.pdf#page=54).

**Projectivity — genuine ambiguity in both texts.** The assertion about the image of a fiber functor holds for modules finitely generated projective on each side. The two dualities give the corresponding finite dual bases. To test projectivity over $B^e=B\otimes_k B^{\mathrm{op}}$, take $B=k[t]/(t^2)$ and the exact strong monoidal functor $V\mapsto B\otimes_k V$ from finite vector spaces. Its unit image $B$ has dimension two. The algebra $B^e$ is local of dimension four, so a finite projective over it would be free and have dimension divisible by four. Even the unit fails that reading. Duality therefore justifies the separate left and right conditions.

<a id="paper-23"></a>

## 23. Bruguières–Lack–Virelizier

*Hopf monads on monoidal categories*

[arXiv v4, pp. 33–34](https://arxiv.org/pdf/1003.1920v4#page=33) and [journal, pp. 786–787](https://www.math.virelizier.com/sources/articles/Monoidal-monads.pdf#page=42).

**§6.1 and Theorem 6.4 — insufficient hypotheses in both texts.** The definition asks only that $C\otimes-$ preserve the relevant equalizers. In abelian groups take the coalgebra with free underlying module $C=\mathbb Zg\oplus\mathbb Zx$ with $g$ grouplike, $x$ primitive relative to $g$, and the flip. It is flat and cocommutative. The coaction $g\otimes m+x\otimes Dm$ is coassociative exactly when $D^2=0$. Cotensor is then the kernel of $D_M\otimes 1-1\otimes D_N$.

Take $M=\mathbb Z^2$ with $D(a,b)=(2b,0)$ and give $N=\mathbb Z$ and $P=\mathbb Z/2$ zero differentials. First taking $M\square N$ leaves the first coordinate with zero differential, so $(M\square N)\square P\cong\mathbb Z/2$. But $N\square P=P$, and $D_M$ vanishes modulo two, so $M\square(N\square P)\cong(\mathbb Z/2)^2$. The monoidal category presupposed by the theorem can therefore fail to exist. Preservation under tensoring on both sides makes both bracketings the same simultaneous equalizer. The stronger assumptions of Lemma 6.3 already suffice in this central case.

<a id="paper-24"></a>

## 24. Bruguières–Virelizier

*The double of a Hopf monad*

[arXiv v2, p. 36](https://arxiv.org/pdf/0812.2443v2#page=36) and [journal under the title *Quantum double of Hopf monads and categorical centers*, pp. 1265–1266](https://www.math.virelizier.com/sources/articles/Double-monad.pdf#page=41).

**Proposition 7.8 — subscript error in both texts.** Put $Z=(Q\rtimes T)(Y)$. The action $a_Y:T Z\to Z$ gives $T({}^{\vee}a_Y):T({}^{\vee}Z)\to T({}^{\vee}T Z)$. The required next arrow is $s^l_Z:T({}^{\vee}T Z)\to{}^{\vee}Z$. Both versions print $s^l_Y$ in the forward formula and use the correct subscript in the proof. The $s^l_Y$ in the inverse formula really does follow a factor $T({}^{\vee}T Y)$ and should stay.

<a id="paper-25"></a>

## 25. Bruguières–Natale

*Exact sequences of tensor categories*

[arXiv v1](https://arxiv.org/pdf/1006.0569v1) and [IMRN Advance Access text at CONICET](https://ri.conicet.gov.ar/server/api/core/bitstreams/00aef0d0-2138-457c-af32-3e0e88e32ef9/content), [journal record](https://doi.org/10.1093/imrn/rnq294). The published text renumbers the sections.

**Theorem 0.1 → 1.1 — false for the paper’s own global-dimension notation.** Both [v1 §6.1](https://arxiv.org/pdf/1006.0569v1#page=36) and journal §7.1 distinguish $\dim$ from $\mathrm{FPdim}$. For Fibonacci the nontrivial dimension $d$ satisfies $d^2=1+d$. In the two Galois-conjugate braided categories the global dimensions $1+d^2$ are $(5\pm\sqrt5)/2$. Their Deligne product has global dimension $5$ but FP dimension $((5+\sqrt5)/2)^2$, excluding any finite-group representation category. The proof uses **FP dimension**, explicitly in journal Lemma 7.4. The intended conclusion concerns tensor equivalence. A nondegenerate braiding on $C_3$-graded spaces, for instance, cannot be braided equivalent to a symmetric representation category.

**Lemma 5.12 and Proposition 5.15 → 6.12 and 6.15 — missing dual in both texts.** The coend convention of §3.3 of the journal gives $H=k^G$ for $\mathrm{Rep}(G)\to\mathrm{Vec}$, and the proof of Theorem 5.24 uses $H^*$ for the algebra acting on trivial objects. The central algebra here is functions on the regular $G$-set with the symmetric crossing. Its equivariant algebra automorphisms are right translations. But $G(k^G)=\mathrm{Hom}(G,k^\times)$. This gives one versus two elements for $C_2$ over $\mathbb F_2$, or two versus six for $S_3$ over $\mathbb C$. Use grouplikes of $H^*$ in the subgroup and isomorphism claims. A left $H^*$-linear coalgebra automorphism of $H^*$ is right multiplication by the grouplike image of $1$. Passing to inverses takes care of the order of composition. Divisibility follows by applying Nichols–Zoeller to the group algebra in $H^*$.

<a id="paper-26"></a>

## 26. Etingof–Gelaki

*Exact sequences of tensor categories with respect to a module category*

[arXiv v1](https://arxiv.org/pdf/1504.01300v1) agrees at these places with [MIT’s original manuscript](https://dspace.mit.edu/entities/publication/40e21b54-9444-4a55-ad0c-f18912bf8116). The [journal text](https://doi.org/10.1016/j.aim.2016.12.021) was accessible through the normalization in §2.6, but I could not verify the later displays in that edition.

**Proposition 2.7, p. 8 — missing endpoint qualification.** Even with base algebra $k$ in finite vector spaces, the zero bimodule has ratio zero. It is an algebraic integer. In the intended indecomposable exact setting, (4) identifies the ratio with a dimension in the dual tensor category. A nonzero simple $Y$ there has $\mathrm{FPdim}(Y)^2\ge1$ since $Y\otimes Y^*$ contains the unit. Additivity gives the lower bound for nonzero objects.

**Proposition 2.10, p. 10 — normalization error.** Under the normalization of §2.6, scaling all weights by $c$ scales both the coefficients of the regular object and the functional used to measure it. The product weights thus require $c^2\mathrm{FPdim}(\mathcal C)\mathrm{FPdim}(\mathcal A)=\mathrm{FPdim}(\mathcal B)$. This gives $c=\sqrt{\alpha}$. Take $\mathcal B=\mathrm{Rep}_{\mathbb C}(C_2)$, $\mathcal A=\mathcal C=\mathcal M=\mathrm{Vec}$ and the forgetful functor. The one weight must square to $2$, whereas the displayed coefficient is $2$. Here §2.8 allows $\mathcal A$ to be strictly smaller than the kernel. In Theorem 2.11(i), applying $F$ to the ordinary regular object gives two copies of the unit in this test. In general the factor there is $\alpha$, since the regular action uses both the module weight and its dual.

**Theorem 3.6(ii)–(iii), p. 17 — both displayed actions fail.** Take $\mathcal B=\mathcal A=\mathcal M=\mathrm{Vec}_{C_2}$, $\mathcal C=\mathrm{Vec}$ and the regular action. Its two matrices together contain all four simple matrix entries, so it is dominant. Normality and the full kernel are immediate. Write $L_i$ for the simple line of degree $i$. In (ii), the simple source object represented by $\mathbf1\boxtimes_{\mathcal A}\mathbf1$ first gives the identity matrix $\bigoplus_i L_i\boxtimes L_i^\vee$ by §2.5. Balancing the second factor against the unit gives the dual-category shifts by $-i$. The final action therefore gives $\bigoplus_i L_{i-i}=\mathbf1^{\oplus2}$.

In (iii), the simple identity module functor first yields $m\mapsto\bigoplus_i(m\otimes L_i)\boxtimes L_i^\vee$. Acting oppositely on the two corresponding rows again gives two unit rows. In each case the endomorphism dimension jumps from one to four. The evaluation $F(X)(m)$ instead selects the matching matrix column, and its dual gives the corresponding pairing in (iii). This counterexample concerns the formulas for the functors.

<a id="paper-31"></a>

## 31. Shimizu

*The pivotal cover and Frobenius-Schur indicators*

[arXiv v4, final accepted manuscript](https://arxiv.org/abs/1309.4539v4). I could not independently check the [journal typesetting](https://doi.org/10.1016/j.jalgebra.2015.01.014).

**[Theorem 7.6(a), Lemma 7.7 and (7.5), pp. 33–35](https://arxiv.org/pdf/1309.4539v4#page=33) — the count is false, the spanning set is correct.** Commuting $x^p y^q g^j$ with $g$ requires $p=mq\bmod N$. Commutation with $x$ requires $j=-p$ unless $p=N-1$, and with $y$ requires the same unless $q=N-1$. The nonzero commutator terms have distinct monomials, so the conditions apply term by term. For $m=1$ there are $N-1$ choices with $p=q<N-1$ and $N$ choices at $p=q=N-1$. Here $S^{-2}$ fixes each monomial in the center. Thus the trace is $2N-1$ for all windings, already $3$ instead of $2$ at $N=2$. For $m\ne1$ the two exceptions cannot coincide. Summing $\omega^{-rp(m-1)}$ over $p$ gives exactly part (b).

**[Remark 5.9 and (1.5)](https://arxiv.org/pdf/1309.4539v4#page=20) — no error.** The author explicitly warns that the lifted forgetful functor need not be Frobenius. Indeed $S^2$ multiplies $x,y$ by $\omega^{-1},\omega^{m^2}$, so the integral $\sum_j g^j x^{N-1}y^{N-1}$ has eigenvalue $\omega^{1-m^2}=\omega^2\ne1$ for $(N,m)=(5,2)$. Any pivotal isomorphism in Remark 5.8 would give an invertible $a$ with $S^2(a)=\omega^2 a$, impossible after applying the counit. Formula (1.5) uses the **right** adjoint at the unit, dual to the left-adjoint value, just as Theorem 5.7 requires.

<a id="paper-32"></a>

## 32. Shimizu

*The monoidal center and the character algebra*

[arXiv v3, accepted manuscript](https://arxiv.org/abs/1504.01178v3). I could not independently check the [journal typesetting](https://doi.org/10.1016/j.jpaa.2016.12.037).

**[(6.10) in the proof of Theorem 6.9, p. 28](https://arxiv.org/pdf/1504.01178v3#page=28) — inverse formula error.** With $D=\dim(\mathcal C)$ and $d_i=\dim(V_i)$, the forward formula gives $\mathfrak F_\lambda(e_{i^*})=d_{i^*}\chi_i/D$. The printed inverse therefore composes to multiplication by $d_{i^*}/d_i$. Section 6.3 assumes pivotality, $D\ne0$ and commutative Grothendieck algebra. All hold in complex $C_3$-graded spaces with pivot given by a primitive character. There $D=3$ and the two nonunit dimensions are $\zeta,\zeta^2$. Replacing the denominator by $d_{i^*}$ fixes the inverse. In the next display that denominator for index $j$ cancels against $\langle\chi_{i^*},e_{j^*}\rangle=d_{j^*}\delta_{ij}$, proving the asserted coefficient.

<a id="paper-33"></a>

## 33. Shimizu

*Integrals for finite tensor categories*

[arXiv v1, §§5.1–5.2 and Theorem 5.8, pp. 22–27](https://arxiv.org/pdf/1702.02425v1#page=22). Only a [journal preview](https://doi.org/10.1007/s10468-018-9777-5) was accessible. The verdict concerns v1.

**Theorem 5.8 — false.** Work over $\mathbb C$ with Sweedler’s algebra $g^2=1$, $x^2=0$, $gx=-xg$, $\Delta x=x\otimes1+g\otimes x$. A left integral is $(1+g)x$. On the adjoint algebra, $x$ acts by $a\mapsto xa-gagx$. This kills $1,x,gx$ and sends $g$ to $-2gx$. The action of $1+g$ kills $gx$, so the integral acts by zero. The two projective covers $H(1\pm g)/2$ each have one composition factor of each sign. The Cartan matrix is all ones, of rank one.

**The trace used in the proof.** For dual bases with $(a_i,b_j)=\delta_{ij}$, [Lorenz–Fitzgerald Tokoly, (10), §2.4.1 and Theorem 3](https://arxiv.org/pdf/1008.4056#page=6) distinguish the Higman trace $\sum_i a_i z b_i$ from the central Casimir map $\sum_i b_i z a_i$. The rank theorem concerns the first, whereas v1 uses the second. Perfect cyclic composition pairings on projective covers would make the endomorphism algebra of their sum symmetric via the sum of the diagonal traces. Then a symmetric form makes the two maps coincide, which removes this obstruction.

<a id="paper-34"></a>

## 34. Shimizu

*Further results on the structure of (co)ends in finite tensor categories*

[arXiv v2, §6.2, p. 26](https://arxiv.org/pdf/1801.02493v2#page=26). Only a [journal preview](https://doi.org/10.1007/s10485-019-09577-7) was accessible. The verdict concerns v2.

**Pointwise radical — false as stated.** Take $A=k[t]/(t^2)$, $J=(t)$ and $S=A/J$. The exact sequence $S\hookrightarrow A\twoheadrightarrow S$ becomes $0\to J\to0$ under the pointwise radical, which fails exactness at $J$. Also $J\otimes_A S=J/J^2\ne0$ whereas $\mathrm{rad}(S)=0$. This example meets §6.2’s finite abelian hypotheses. The projective covers in paper 33 give the same failure in a finite tensor category. In the category of right exact functors use the bimodule inclusions $J^n\hookrightarrow A$. The quotient functors are $M\mapsto M/J^nM$, as in (6.5). The pointwise kernels are $J^nM$ and can differ from the categorical kernels evaluated at $M$, namely $J^n\otimes_A M$.

<a id="paper-36"></a>

## 36. Etingof–Gelaki

*On the exponent of finite-dimensional Hopf algebras*

[arXiv v2](https://arxiv.org/pdf/math/9812151v2) · [Mathematical Research Letters 6 (1999), pp. 131 and 136](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806606881747529729-1806606881747529729-70feea581116ae670fefb91e58150b01.pdf#page=6).

**Corollary 4.4. Real discrepancy in the hypotheses. Truth unresolved here.** The journal introduction describes the braided input with both semisimplicity and cosemisimplicity. The corollary requires both for $H$ but only semisimplicity for the braided $B$. The proof cites [Kashina, Theorem 6](https://doi.org/10.1080/00927879908826492). I could not inspect the full text of that cited theorem, so the following is an independent test of the claim's strength.

Take $H=k$ with the trivial action and coaction. The asserted bound on the **order of the antipode** is $2(\dim H)^3=2$. Thus every finite-dimensional semisimple ordinary Hopf algebra over this field would satisfy $S^2=1$. Conversely suppose this last assertion holds. The bosonization $A=B\#H$ is semisimple by the smash-product averaging argument. On $B\#1$ the antipode formula gives

$$
S_A^2(b\#1)=\big(S_H(b_{(-1)})\cdot S_B^2(b_{(0)})\big)\#1 .
$$

Here $S_H^2=1$. The action of $b\mapsto S_H(b_{(-1)})\cdot b_{(0)}$ is the Drinfeld element on the Yetter–Drinfeld module, up to the inverse convention. Its order divides $\exp H$ by Theorem 2.5, so involutivity of $A$ gives $S_B^{2\exp H}=1$. Theorem 4.3 now gives the bound. This proves the advertised equivalence over a fixed field. If $B$ is also cosemisimple, dual averaging makes $A$ cosemisimple and [ordinary involutivity](https://arxiv.org/abs/math/9805106) applies. Characteristic zero already supplies involutivity of semisimple $A$. The ordinary cubic bound and the characteristic-zero triangular refinement are unaffected. I found neither a disproof nor a justification for dropping the extra hypothesis in general positive characteristic.

<a id="paper-37"></a>

## 37. Etingof–Gelaki

*On the quasi-exponent of finite-dimensional Hopf algebras*

[arXiv v2, §5](https://arxiv.org/pdf/math/0109196v2#page=8) → [Mathematical Research Letters 9 (2002), pp. 284–286](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2002/0009/0003/MRL-2002-0009-0003-a005.pdf#page=9).

**The presentation issue is fixed in print.** The sentence across pp. 284–285 explicitly imposes the analogous relations on nonsimple root vectors. This is a substantive change from v2. To test the older literal list, use the unrestricted specialization for $A_2$, $p=5$. Its ordered root monomials have independent exponents (the [PBW theorem, Theorem 5.18 and Corollary 6.3](https://arxiv.org/pdf/2512.23503)). The simple fifth powers and $K_i^5$ are central by the quantum Serre and commutator relations. Quotienting by just $E_i^5,F_i^5,K_i^5-1$ therefore truncates only those exponents. Powers of $Z=E_1E_2-q E_2E_1$ remain independent. In particular $Z^5\ne0$.

For $\Delta E_i=E_i\otimes1+K_i\otimes E_i$, the additional mixed term of $\Delta Z$ besides $Z\otimes1$ and $K_1K_2\otimes Z$ is $(q^{-1}-q)E_2K_1\otimes E_1$. In that order with the mixed term in the middle, the three terms commute pairwise up to the same primitive fifth root. The quantum binomial formula gives $\Delta Z^5=Z^5\otimes1+1\otimes Z^5$. The ideal generated by this primitive is nonzero and is strictly inside the augmentation ideal, since the defining three-dimensional representation kills $Z^5$ and retains $E_1$. Also $\det A_2=3$ is prime to 5. A nonzero primitive in characteristic zero cannot survive in a finite-dimensional Hopf algebra, by comparing mixed terms in the coproduct of a minimal polynomial. This independently verifies the objection to the abbreviated list without needing an oscillator model.

**Theorems 5.1, 5.3 and 5.7. The remaining construction tasks in the register do not refute the published results.** For 5.1 the journal uses the first coradical layer. [Davydov–Etingof–Nikshych, Lemma 2.5](https://arxiv.org/pdf/1703.06543#page=6) also gives the simplicity argument under the same coprimality hypotheses. A nonzero Hopf ideal meets that layer. A torus identification kills some simple root by the invertible Cartan pairing modulo $p$. Otherwise the distinct torus characters separate the positive and negative simple-root terms, and the coproduct separates their group translates. Killing one root forces $K_i=1$ by the commutator and odd order, and propagates along the connected diagram. Perfect pairing of two separately constructed Borels is not an extra assumption of this proof.

In 5.3 the passage from an ordinary highest-weight module $Y$ to a quantum module is terse but standard. Specialize its free weight lattices in the divided-power Weyl module ([Sawin, pp. 6–7](https://arxiv.org/pdf/math/0308281#page=6)). The dimensions are unchanged. The root $p$th powers vanish by the quantum factorials, and $K_i^p=1$. Some positive highest-weight coefficient lies strictly below $p$ by the ordinary root string bound $\lambda_i+1\le\dim Y<p$, so the restriction is nontrivial. The determinant condition follows too. In type $A_{n-1}$, $\dim Y\ge n$, and elsewhere the only possible prime divisors are 2 and 3, with 3 occurring for $E_6$.

Twisting preserves the underlying algebra. Corollary 4.11 gives a finite group of exponent dividing the prime $p$, whose irreducible degrees are powers of $p$. Its action on this module is therefore by a sum of characters. The Hopf image is the whole small quantum group by 5.1, so tensor products and duals detect the group, forcing it to be abelian.

For 5.7 the vector module in type A has the quantum determinant relation, giving **at most** $n-1$ independent characters. The stronger equality in one sentence of the proof is unnecessary. In B, C and D the self-dual vector module pairs each nontrivial character with its inverse, giving rank at most half the dimension rounded down. Self-duality here follows already from the usual paired vector weights and opposite simple-root arrows. For the vector module the weight lines are connected by length-one strings, with just the middle length-two string in type B. Its coefficients remain nonzero for the indicated $p$. Thus the vector module stays simple, and the dual has the same highest weight. Low-rank coincidences use $B_2=C_2$, $D_3=A_3$ and $B_1=A_1$. The argument for 5.3 with general $Y$ does not require simplicity after specialization.

<a id="paper-39"></a>

## 39. Schauenburg

*A Higher Frobenius-Schur Indicator Formula for Group-Theoretical Fusion Categories*

[arXiv v1, pp. 15–18](https://arxiv.org/pdf/1502.02906v1#page=15) · [2015 article](https://doi.org/10.1007/s00220-015-2437-2) · [Erratum, pp. 894–895, online 2016, print 2017](https://link.springer.com/content/pdf/10.1007/s00220-016-2770-0.pdf#page=2)

**Corollary 5.3 and Theorem 6.1 — genuine and already corrected.** In the author's convention, $r=gh$ and $a=r^{-m}\in S$. The adapting cochain in the erratum gives

$$
\frac{\eta(r,a)}{\eta(a,r)}
=\frac{\omega(g,h,a)\omega(a,g,h)}{\omega(g,hah^{-1},h)}
=\alpha_a(g,h)
$$

by (2.2), since $ra=ar$. This term of (5.6) must accompany $\omega(g,g^{-1}ag,g^{-1}a^{-1}g)$ even for trivial subgroup cochain. For the double the surviving extra factor is $\alpha_{x^m}(g,x)$ on $(gx)^m=x^m$. Reversing the associator in §2 inverts the cocycle and its transgression.

A check using (5.7) on $C_4$ makes the discrepancy visible. Take $\omega=\kappa$, $g=m=2$ and $\chi(x)=e^{\pi i x/4}$ on representatives $0,\dots,3$. Its coboundary is $\alpha_2$. The four terms of (6.2) before averaging are $(-1,1,-1,-1)$ by $\pi_2(y)=\kappa(y,y,y)$. They give $-1/2$, impossible for a second indicator. The extra factors $(1,1,1,-1)$ give zero.

**Proposition 5.2, (5.8) — separate error confirmed in v1.** For $C_5$, $H=1$, $p=\mathrm{id}$, $g=k=2$, $t=1$, $m=5$, the original pointed indicator is 1. The middle factor is $\kappa(2,3,2)=\zeta^2$ while the last is $\zeta^{-4}=\zeta$. The last expression agrees with the recurrence. Each addition of $k$ modulo $N$ with a carry contributes $\zeta^k$ in the forward recurrence of Definition 2.2. There are $mk/N$ carries in $m=sN/\gcd(k,N)$ steps. The indicator uses $\pi_{-m}$, giving $\zeta^{-stk^2/\gcd(k,N)}$ after twisting by the $t$th power. The erratum does not address this equality. I could not check the corresponding line in the full 2015 typeset article.

<a id="paper-40"></a>

## 40. Turaev–Vainerman

*The Tambara-Yamagami categories and 3-manifold invariants*

[arXiv v2, p. 7](https://arxiv.org/pdf/1009.1798v2#page=7) · [Journal, p. 141](https://ems.press/content/serial-article-files/44229#page=11)

**Remark 2.2(iii) — reversed equality in both texts.** The printed existential equality always holds at $a=0$, whereas $\nu_2(m)=\nu=\pm1$. More generally the radical of $\chi^{-k}$ is $A_k$, and $\mu^{-k}$ restricts to a character there. Expanding the squared modulus of the sum of $\mu^{-k}$ gives $|A|\sum_{a\in A_k}\mu(a)^{-k}$. By character orthogonality this vanishes precisely for a nontrivial restriction, i.e. some $\mu(a)^k\ne1$. Lemma 2.1 and formula (3) of the preprint already give this argument. Changing the refinement by a character leaves the test on $A_k$ unchanged.

<a id="paper-41"></a>

## 41. Etingof–Rowell–Witherspoon

*Braid group representations from twisted quantum doubles of finite groups*

[arXiv v1, §4](https://arxiv.org/pdf/math/0703274v1#page=4) · [Journal, pp. 36–37](https://msp.org/pjm/2008/234-1/pjm-v234-n1-p03-p.pdf#page=6)

**Theorem 4.2 — endpoint counterexample in both texts.** For $G=1$, $n=2$, $V=k^2$, the flip swaps $e_1\otimes e_2$ and $e_2\otimes e_1$ even in characteristic two. The stated $G(1,1,1)$ has no nontrivial subquotient. Lemma 2.1(ii) gives finiteness for direct sums but does not transfer that particular bound.

For $|G|>1$ the regular module does detect the strand permutation. On the span of the basis vectors $\delta_e a$ the braiding acts by flips for a normalized cocycle. There are at least two such basis vectors, so permuting their tensor positions detects all of $S_n$. The action on a direct sum of regular modules also permutes the copy indices by that same permutation, hence factors through the regular-module braid image. Taking quotients now gives the bound. For $G=1$ the action factors through $S_n$ directly.

<a id="paper-44"></a>

## 44. Natale

*A Jordan–Hölder theorem for weakly group-theoretical fusion categories*

[Final revised arXiv v2, §5.2, p. 13](https://arxiv.org/pdf/1506.00250v2#page=13) · [Math. Z. article](https://doi.org/10.1007/s00209-015-1601-x) · [Earlier Hopf paper, pp. 1–2](https://arxiv.org/pdf/1407.0931v1#page=1)

**Corollary 5.2 — genuine base-case mismatch on a literal reading.** Definition 1.1 belongs to the *earlier Hopf paper* cited as [12]. In the category paper (1.1) is a displayed series. With the usual nontrivial simple groups, $\mathrm{Vec}$ has no nontrivial step, and §3.1 allows length zero. The earlier paper defines simplicity by absence of proper nontrivial normal Hopf subalgebras and assigns length one to a simple algebra. Applied literally to $k$, this yields the single factor $k$ while $\mathrm{Rep}(k)$ gives none. Use length zero for $k$ or exclude it. This checks the final revised manuscript in the nilpotent setting of §5.2. I could not inspect the typeset corollary.

<a id="paper-46"></a>

## 46. Natale

*On weakly group-theoretical non-degenerate braided fusion categories*

[arXiv v1, pp. 15–16](https://arxiv.org/pdf/1301.6078v1#page=15) · [Journal, pp. 1057–1059](https://ems.press/content/serial-article-files/30590?nt=1#page=15)

**Proofs of Theorems 8.1 and 8.2 — both omissions confirmed in print.** The shape $p^a q^b c$ with $c$ square-free fails exactly when three or more primes occur with multiplicity at least two. The possible square-free products of three primes below $\sqrt{1800}$ are $30,42$. The odd ones below $\sqrt{33075}$ are $105,165$. No further multiple of their squares fits the respective bounds and parity. So the proofs overlook $1764$ and $27225$.

**Why the conclusions survive.** Here is a repair using [Etingof–Nikshych–Ostrik, Theorem 2.11, Corollary 7.2, Proposition 7.4 and the argument of Lemma 9.3](https://arxiv.org/pdf/0809.3031v2#page=20). Take a smallest nonsolvable nondegenerate category of dimension $n$ dividing $(pqr)^2$ for three distinct primes. A proper nontrivial nondegenerate subcategory splits off. A nontrivial Tannakian $\mathrm{Rep}(G)$ reduces the dimension to $n/|G|^2$, and $G$ is solvable since its order divides $pqr$. Both contradict minimality by factorization or Natale's Proposition 4.1.

Any nontrivial proper integral fusion subcategory is then slightly degenerate with just two invertibles and trivial simple stabilizers by Lemma 7.1. It has dimension at most $n/2$. Its existence forces $2\mid n$, so write $p=2$. Odd noninvertible dimensions can only be $q,r,qr$ by square divisibility. The first two force a Tannakian subcategory by Proposition 7.4. A fermion pair of dimension $qr$ plus the unit exceeds $n/2$. If all noninvertibles have even dimension, (7.1) expresses the even dimension of $X\otimes X^*$ for any such $X$ as one plus a sum of even numbers. Thus that subcategory must be sVec. This disposes of a nonintegral ambient category by its elementary abelian dimension grading with integral neutral part (Vec or sVec). It also excludes sVec in an integral ambient category since its centralizer would then be sVec and $n=4$, a solvable prime-power case.

In the remaining integral case there is no nontrivial symmetric subcategory. The pointed part must be trivial and prime-power dimensions greater than one are excluded by Corollary 7.2. The dimension $pqr$ is impossible since its square alone would exhaust $n$. Only $pq,pr,qr$ remain. All three must occur, since a common prime divisor contradicts (7.1) modulo that prime.

For $d_X=qr$, orthogonality $\sum_Y(S_{XY}/d_X)d_Y=0$ for unnormalized $S$ forces a nonzero term with $d_Y=pq$ modulo $r$. Both $S_{XY}/d_Y$ and $S_{XY}/d_X$ are algebraic integers, so the latter is divisible by $p$. Some conjugate of its squared modulus is at least $p^2$ by the norm. Yet the row sum of squared moduli is $n/(qr)^2\le p^2$ in every conjugate, already including 1 from the unit. This contradiction proves solvability in the omitted cases.

<a id="paper-47"></a>

## 47. Bruillard et al.

*Fermionic Modular Categories and the 16-fold Way*

[Post-referee v3, p. 10](https://arxiv.org/pdf/1603.09294v3#page=10) and [pp. 19–21](https://arxiv.org/pdf/1603.09294v3#page=19) · [Journal article](https://doi.org/10.1063/1.4982048). I could verify the two passages in v3 only.

**Theorem 2.7 — the last clause is false in v3.** Take the pointed modular category on $C_2^2$ with trivial associator and $c((a,b),(c,d))=(-1)^{ad}$. Its twist is $(-1)^{ab}$ and its monodromy pairing is nondegenerate. Write $f=(1,1)$. Use two copies with distinguished fermion $(0,f)$. The even labels are $C_2^2\times\{0,f\}$, leaving four orbits. On representatives the normalized matrix $H$ has entries $(-1)^{ad+bc}/2$. Orthogonality gives $H^2=I$, and $T^2=I$. Sending both $S,T$ to $H$ satisfies $S^2=(ST)^3=I$ and restricts to the required action. This is even a linear extension to $\mathrm{PSL}_2(\mathbb Z)$. A nontrivial duality permutation $S^2$ would obstruct a projective extension, but rank alone does not.

**Theorem 3.15(i) and (3.3) — sign failure with the displayed crossing in v3.** In one copy of the same example take the odd object $x=(1,0)$. Then $x\otimes_\alpha x=f$, $c(f,x)=1$, $c(x,f)=-1$. With left insertion, the forward associator on $(x,x,x)$ is the scalar $w$ and the new crossing on $(x,x)$ is $v=e^{\pi i/4}$. The hexagon for crossing $x$ past $x\otimes_\alpha x$ reads $-w^2=wv^2$. The reverse one gives $w^{-2}=w^{-1}v^2$. Thus $v^2=-w=w^{-1}$, incompatible with $w=i$. Taking $w=-i$ fixes this. Replacing $c_{f,X}$ by $c_{X,f}^{-1}$ also flips the odd-triple sign because the odd monodromy is $-1$. This tests the formula for the construction, leaving the possibility of the claimed action with coherent choices intact.

<a id="paper-48"></a>

## 48. Ng–Rowell–Wang–Zhang

*Higher central charges and Witt groups*

[arXiv v3, pp. 16 and 29](https://arxiv.org/pdf/2002.03570v3#page=16) · [Journal, p. 19](https://par.nsf.gov/servlets/purl/10321474#page=19) and [p. 33](https://par.nsf.gov/servlets/purl/10321474#page=33)

**Remark 4.7 — false on the stated domain in both editions.** Section 3 allows *all* sign functions. At the identity, $F(u,g)(1)=g(1)u$. Taking $u=\gamma=-1$ and $g$ constantly $-1$ makes the factor $\sigma(\gamma)/\sigma^{-1}(\gamma)$ identically 1, so $F$ agrees with the identity pair everywhere. On the subgroup $g(1)=1$ evaluation recovers $u$, after which the formula recovers $g$. Categorical signatures satisfy this normalization, so Proposition 4.8 is safe.

**Paragraph before Remark 6.10 — local omission, already clarified in the same paragraph.** The opening characterization of $A_p$ at odd $p$ overlooks the identity. The final sentence explicitly imposes order two, as required. Indeed for a metric $p$-group of order $p^a$ the signature is trivial exactly for even $a$ by the conjugates of $\sqrt{p^a}$. For odd $p$, diagonalizing into cyclic forms and reducing by isotropic subgroups removes even exponents and reduces odd ones to exponent one. In even dimension over $\mathbb F_p$ the two Witt possibilities are zero and the anisotropic plane. The latter has order two since negating its form preserves its discriminant.

<a id="paper-49"></a>

## 49. Schopieray

*Norm, trace, and formal codegrees of fusion categories*

[arXiv v1, p. 13](https://arxiv.org/pdf/2005.13760v1#page=13) · [Journal, §4.2](https://www.sciencedirect.com/science/article/pii/S0021869320305378)

**Proposition 4.11 — genuine endpoint in both texts. Corollary 4.12 — true as stated.** In $\mathrm{Vec}$ the one-element basis gives formal codegree 1, degree 1 and no positive prime valuation of its norm. The proof's nonidentity Galois automorphism is unavailable. The degree conclusion for square-free norm still holds here.

For an independent check of the repair, suppose all valuations are $<d_f/2$. Total positivity ensures $\mathbb Q(f^2)=\mathbb Q(f)$ since no two distinct conjugates are negatives. The norm valuations double. Corollary 4.3 and Theorem 4.4 therefore apply both to $f$ and to the formal codegree $f^2$ of $\mathcal C\boxtimes\mathcal C$ (tensor the two representations). This forces both ranks to be $d_f$. But the second rank is the square of the first, forcing rank one. Thus outside $\mathrm{Vec}$ some valuation is at least $d_f/2$, which gives the desired bound for square-free norm.

<a id="paper-50"></a>

## 50. Ng–Wang–Zhang

*Modular categories with transitive Galois actions*

[arXiv v3, p. 31](https://arxiv.org/pdf/2007.01366v3#page=31) · [Journal, p. 1303](https://par.nsf.gov/servlets/purl/10384010#page=33)

**Theorem 7.6(ii) — repeated subscript confirmed in print.** Both sides read $d_{\hat\mu}^2$. Use $d_{\hat\sigma}^2$ on the left. Equality of the squares would make the two dimensions agree up to a sign. By (i), applying every Galois label to those dimensions gives rows of the reduced $S$-matrix agreeing up to that same sign, contradicting invertibility for distinct orbits. Tensoring by the fermion preserves the square, which explains the two labels per orbit. An integral square must be 1 since it is a positive algebraic unit by Lemma 7.2, leaving just the unit orbit. Part (iii) is consistent.

<a id="paper-51"></a>

## 51. Reutter

*Uniqueness of unitary structure for unitarizable fusion categories*

[arXiv v2, p. 2](https://arxiv.org/pdf/1906.09710v2#page=2) · [Journal, p. 39](https://link.springer.com/content/pdf/10.1007/s00220-022-04425-7.pdf#page=3) · [Galindo v3, Remark 3.1 and Theorem 3.2, pp. 3–4](https://arxiv.org/pdf/1209.2022v3#page=3)

**Corollary 6 — no error in Reutter's inference.** Reutter cites automatic unitarity and combines it with Theorem 5. Galindo's 2024 revision explains why an equivalence of centers alone need not be equality. For a braiding $c$, choose a central isomorphism $f:(X,c_{-,X})\to(Y,\tau)$ with $\tau$ unitary using that equivalence. Centrality gives $\tau_S(1\otimes f)=(f\otimes1)c_{S,X}$. Naturality of $c$ and cancellation give $\tau_S=c_{S,Y}$. Now take the unitary part of $f$ in the underlying category. Naturality with this unitary transports unitarity back to $c_{S,X}$. This supplies exactly the comparison the older argument lacked.

<a id="paper-52"></a>

## 52. Calegari–Morrison–Snyder

*Cyclotomic integers, fusion categories, and subfactors*

[2011 article, p. 846](https://math.uchicago.edu/~fcale/papers/cyclotomic.pdf#page=2) · [arXiv v2, p. 2](https://arxiv.org/pdf/1004.0665v2#page=2) · [arXiv v3, 22 December 2026, p. 2](https://arxiv.org/pdf/1004.0665v3#page=2) · [Authors' change note, p. 4](https://arxiv.org/pdf/1004.0665v3#page=4)

**Theorem 1.0.5 — correct historical finding, fixed in v3.** The integer 2 is its only conjugate and has house 2. For every nonzero integer $n$, $0<|\pi/n|\le\pi$, hence $2\cos(\pi/n)<2$. This rules out the older wording. Version 3 lists 2 separately in the theorem and explains the change. The interval strictly above 2 is unaffected.
