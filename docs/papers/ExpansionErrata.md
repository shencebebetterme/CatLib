# Current errata from the 52-paper expansion

**24 December 2026** · [Paper index](Expansion.md) · [Independent review](ExpansionErrataReview.md) · [CatLib source snapshot](https://github.com/shencebebetterme/CatLib/tree/eed035e842807d76a8fb356ea8e9cd0240831fb8)

**18 papers** have a confirmed error in a statement, formula or proof in the latest edition checked. [Two proof gaps](#unresolved-proof-gaps) are listed separately. Paper 5 appears in both sections for different results, giving **19 distinct papers**.

For published papers, the disputed passage was checked in the journal and against any later revision or correction identified in the review. For papers 5 and 10 the cited preprint is the latest version identified. Findings confined to an earlier manuscript, ambiguous conventions and formalization limits are excluded. For 12 papers, at least one disputed passage could be checked only in a manuscript despite a later publication. Those findings remain in the [full review of all 35 flagged papers](ExpansionErrataReview.md).

## Confirmed errata

| Paper | Affected claim |
|---|---|
| [1. Natale](#paper-1) | Centrality for a tensor generator and the unit in two corollaries |
| [5. Dong–Schopieray](#paper-5) | A missing formal codegree in the Ising example |
| [7. Gelaki–Naidu](#paper-7) | The nilpotency lower bound and the product coefficient |
| [10. Drinfeld et al.](#paper-10) | The tensor-power test for membership in a Hall factor |
| [11. Natale](#paper-11) | The multiplier of the specified projective operators |
| [15. Davydov–Simmons](#paper-15) | Naturality of the exact sequence and the associator formula |
| [16. Davydov–Nikshych](#paper-16) | Uniqueness, the two symmetric cases and the action on the radical |
| [17. Kong–Runkel](#paper-17) | The missing nonzero hypothesis for the full center |
| [21. McCurdy–Street](#paper-21) | Realization of a weak Yang–Baxter operator in sets |
| [23. Bruguières–Lack–Virelizier](#paper-23) | Associativity of cotensor products |
| [24. Bruguières–Virelizier](#paper-24) | The antipode subscript in the forward formula |
| [25. Bruguières–Natale](#paper-25) | Global dimension and the dual of the induced Hopf algebra |
| [40. Turaev–Vainerman](#paper-40) | The vanishing test for even indicators |
| [41. Etingof–Rowell–Witherspoon](#paper-41) | The proposed monomial bound for the trivial group |
| [46. Natale](#paper-46) | Two omitted dimensions in the proofs of solvability |
| [48. Ng et al.](#paper-48) | Normalization for injectivity of the transform |
| [49. Schopieray](#paper-49) | Existence of a prime divisor at norm one |
| [50. Ng–Wang–Zhang](#paper-50) | A repeated subscript in the squared-dimension inequality |

Each entry identifies the affected statement and the scope of the correction. The review gives the mathematical arguments independently of Lean. The CatLib links point to the corresponding formalizations.

<a id="paper-1"></a>

### 1. Natale

[Faithful simple objects, orders and gradings of fusion categories](https://arxiv.org/abs/1110.1686v1) · [Journal, pp. 1497, 1501](https://msp.org/agt/2013/13-3/agt-v13-n3-p07-p.pdf#page=9) · [Review](ExpansionErrataReview.md#paper-1)

[Guide](../../papers/P20111008_Natale_FaithfulSimpleObjects/README.md) · [Lean reader](../../papers/P20111008_Natale_FaithfulSimpleObjects/Main.lean) · [Axiom checks 1](../../Tests/FaithfulSimple.lean) · [Axiom checks 2](../../Tests/GeneralizedTambaraYamagami.lean)

**Proposition 3.3, last sentence (v1 Proposition 3.5) · Centrality.** Under the definition of faithfulness in §3, a simple tensor generator can have a noncentral right coideal acting by scalars. Let $s=(01)$ act on $S_4$ by conjugation. In $k^{S_4}\# kC_2$, the orbit of $x=(0123)$ and $y=sxs$ gives a simple tensor generator. Functions constant on $\langle yx^{-1}\rangle t$ form a right coideal in $RZ(\pi)$. The indicator of $t(0)=3$ belongs to it but does not commute with $s$. An injective algebra representation would suffice for the asserted centrality. [Orbit module](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20111008_Natale_FaithfulSimpleObjects/Main.lean#L268)

**Corollaries 4.3 and 4.4(ii) · Unit object.** Use the least positive tensor power containing the unit for the order, as intended immediately after Definition 3.1. The parity assertion needs a **nonunit** self-dual simple. In $\mathrm{Vec}_{C_3}$ the unit is self-dual and the dimension is 3. For the prime-power assertion, $\mathrm{Vec}$ has dimension $1=p^0$, so the exponent must be allowed to be zero. [Parity](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20111008_Natale_FaithfulSimpleObjects/Main.lean#L175) · [Prime powers](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20111008_Natale_FaithfulSimpleObjects/Main.lean#L176)

<a id="paper-5"></a>

### 5. Dong–Schopieray

[Near-integral fusion](https://arxiv.org/abs/2407.15955v1) · [arXiv v1](https://arxiv.org/pdf/2407.15955v1#page=14) · [Review](ExpansionErrataReview.md#paper-5)

[Guide](../../papers/P20240722_Dong_Schopieray_NearIntegral/README.md) · [Lean reader](../../papers/P20240722_Dong_Schopieray_NearIntegral/Main.lean) · [Axiom checks](../../Tests/NearIntegral.lean)

**Corollary 3.5, p. 14 · Formal codegrees.** Remove the Perron representation of the complement before taking codegrees. Deleting its numerical codegree $N$ can erase the contribution of another representation. In the Ising ring with basis $1,g,\rho$, the character $(1,-1,0)$ has codegree $2=N$ and the two characters $(1,1,\pm\sqrt2)$ have codegree 4. The set is therefore $\{2,4\}$. The printed exclusion leaves only 4. In general, keep the codegrees of all non-Perron irreducibles of the complement and append $N+d^2$ and $N+(\kappa-d)^2$, where $d$ is the FP dimension of the exceptional simple and $\kappa$ its multiplicity in its square. [Ising witness](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20240722_Dong_Schopieray_NearIntegral/Main.lean#L90) · [Corrected list](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20240722_Dong_Schopieray_NearIntegral/Main.lean#L89)

The separate question of commutativity is discussed under [Proposition 4.4](#gap-5).

<a id="paper-7"></a>

### 7. Gelaki–Naidu

[Some properties of group-theoretical categories](https://arxiv.org/abs/0709.4326v1) · [Journal, pp. 2635, 2638–2639](https://www.sciencedirect.com/science/article/pii/S0021869309004165) · [Review](ExpansionErrataReview.md#paper-7)

[Guide](../../papers/P20070927_Gelaki_Naidu_GroupTheoretical/README.md) · [Lean reader](../../papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean) · [Axiom checks](../../Tests/DoubleCosetGrading.lean)

**Proposition 3.5 · Counterexample to the lower bound.** Coarsen the grading of $\mathrm{Vec}_{S_3}$ by the stabilizer of 0. The two double cosets have support rule $x^2=1+x$. The whole $x$ component realizes both labels in its square, while each simple line times its own dual gives only the unit. The label series never terminates although the category is nilpotent. Compatibility suffices for the upper bound. The lower bound follows if each simple pair realizes every allowed output degree. [Double cosets](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean#L46) · [Sufficient hypothesis](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean#L36)

**Theorem 5.2, (5)–(7) · Product coefficient.** Take $G=C_2\times C_2$ generated by $x,h$, $H=\langle h\rangle$, representatives $1,x$, $\psi=1$, and $\omega=\delta j$ with $j(x,h)=2$ and all other entries 1. The multipliers are trivial. With trivializations 1, (5) gives $\beta(x,x)(h)=1/2$. Its coboundary at $(h,h)$ is $1/4$, contradicting (6). The value in (7) cannot be a character of $C_2$. [Scalar test](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean#L186)

The corrected coefficient accounts for moving the action across the balanced product and for changing representatives from $xy$ to $xyk$. This includes the factor $\psi(b,k)/\psi(k,k^{-1}bk)$ with $b=(xy)^{-1}h(xy)$. The extension description survives with the corrected coefficient. [Coefficient](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean#L192) · [Compatibility](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070927_Gelaki_Naidu_GroupTheoretical/Main.lean#L193)

<a id="paper-10"></a>

### 10. Drinfeld et al.

[Group-theoretical properties of nilpotent modular categories](https://arxiv.org/abs/0704.0195v2) · [arXiv v2](https://arxiv.org/pdf/0704.0195v2#page=20) · [Review](ExpansionErrataReview.md#paper-10)

[Guide](../../papers/P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/README.md) · [Lean reader](../../papers/P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/Main.lean) · [Axiom checks](../../Tests/NilpotentModular.lean)

**Theorem 6.10, (24), used again in Theorem 6.12 · Hall factors.** In symmetric $\mathrm{Vec}_{C_2\times C_3}$ let $p=2$ and $X=\mathbf1\oplus g$ with $g$ of order three. Every positive tensor power of $X$ contains the unit, but $X$ lies outside the $2$-factor. Apply the test separately to every simple constituent. This suffices for uniqueness of the factors. [Uniqueness](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070402_Drinfeld_Gelaki_Nikshych_Ostrik_NilpotentModular/Main.lean#L59)

<a id="paper-11"></a>

### 11. Natale

[On the Equivalence of Module Categories over a Group-Theoretical Fusion Category](https://arxiv.org/abs/1608.04435v3) · [Journal, p. 6](https://sigma-journal.com/2017/042/sigma17-042.pdf#page=6) · [Review](ExpansionErrataReview.md#paper-11)

[Guide](../../papers/P20160815_Natale_ModuleEquivalence/README.md) · [Lean reader](../../papers/P20160815_Natale_ModuleEquivalence/Main.lean) · [Axiom checks](../../Tests/ModuleConjugacy.lean)

**Lemma 3.3 · Counterexample to the multiplier.** In the regular bimodule take $G=H=L=C_3$, generator $a$, $g=1$ and $\psi=\xi$ equal to $-1$ at $(a,a)$ and 1 elsewhere. Put $w=d\psi$. The actual multiplier at $(a,a)$ is 1 and the printed one is $-1$. The claimed operator equation already differs on the identity basis vector. [Operator test](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20160815_Natale_ModuleEquivalence/Main.lean#L69)

Write $a'=g^{-1}ag$. Inverting translation out of the $g$ fiber uses $w(g,a',(a')^{-1})$. Replacing $ag$ by $g$ in that slot gives the actual multiplier $c_g$. Alternatively rescale the operators by $\lambda_g(a)=w(ag,a',(a')^{-1})/w(g,a',(a')^{-1})$. The printed $\alpha_g=c_g\,d\lambda_g$, so Lemma 3.5 and the equivalence criterion survive. [Coboundary comparison](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20160815_Natale_ModuleEquivalence/Main.lean#L57)

<a id="paper-15"></a>

### 15. Davydov–Simmons

[Third Cohomology and Fusion Categories](https://arxiv.org/abs/1704.02401v2) · [arXiv v2](https://arxiv.org/pdf/1704.02401v2#page=21) · [Journal, pp. 293, 296, 300](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1805806119270367234-1805806119270367234-92018f1fee2deb94008d0d263968cf9d.pdf#page=19) · [Review](ExpansionErrataReview.md#paper-15)

[Guide](../../papers/P20170407_Davydov_Simmons_ThirdCohomology/README.md) · [Lean reader](../../papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean) · [Axiom checks](../../Tests/ThirdCohomology.lean)

**Example B.1.3 and Remark 3.3.2, v2 · Naturality.** Write $D$ for the embedded finite abelian group and put $H(D)=\ker(1+\tau)/\operatorname{im}(1-\tau)$ on $D\otimes D$, where $\tau$ swaps the factors. In $C_4$, the nonzero element 2 has $2\otimes2=0$. The inclusion $C_2\hookrightarrow C_4$ acts by zero on $H$ and injectively on two-torsion. Reduction $C_4\twoheadrightarrow C_2$ acts by zero on $H$ and isomorphically on the quotient by doubles. Neither proposed natural identification works. [Cyclic tests](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L161)

**Lemma 3.4.6 and Theorem 3.4.7, v2 · Cokernel.** For an extension of $C_4$ by $C_4$ with parameter $4\widetilde1$, the induced extension under reduction has parameter $4\widetilde1$ modulo two. This reduction is nonzero on the cokernel, unlike its action on $H$. The natural sequence is

$$
0\longrightarrow H(D)\longrightarrow\mathrm{Lex}(D)\longrightarrow
\mathrm{Ext}^1(\widehat D,D)^\tau\longrightarrow D/2D\longrightarrow0.
$$

Version 2 uses $H(D)$ at both ends. For each fixed $D$ the two end groups are abstractly isomorphic, so pointwise exactness survives. [Cokernel test](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L184) · [Pointwise theorem](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L204)

**Theorem A.1.4, (24) in v2 · Pentagon.** The same formula appears in journal Theorem A.4, (22). Take $B=C_2^2$ with basis $x,y$, $E=B\times B$ and projection to the first factor. Start with $c_0(a,b)=(-1)^{a_2\cdot b_1}$ and change basis by a sign cochain negative only at $((x,0),(0,x))$. Use trivial kernel multiplication and $s(a)=(a,0)$ except $s(x+y)=(x+y,x)$. At $(x,x,y,y)$ the two sides of the pentagon have factors $(1,1)$ and $(1,-1,1)$. The [finite calculation](../../scripts/check_expansion_errata.py) gives 32 failures among 256 quadruples and none for the replacement below. [Values](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L137) · [Failure](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L138)

**Replacement for (24).** With forward associator $\omega$, crossing $c$ and kernel multiplication $\delta\eta=\omega^{-1}$, set $s_x=s(x)$, $r=s_{x+y+z}$ and $\gamma(x,y)=s_x+s_y-s_{x+y}$. Write $u=\gamma(x,y)$, $v=\gamma(y,z)$, $w=\gamma(x+y,z)$ and $t=\gamma(x,y+z)$. The corrected quotient cocycle is

$$
\frac{\omega(s_x,s_y,s_z)\,\omega(r,t,v)\,c(s_{x+y}+s_z,u)\,\eta(t,v)}
{\omega(s_x,s_{y+z},v)\,\omega(u,s_{x+y},s_z)\,\omega(r,w,u)\,c(s_{x+y},u)\,\eta(w,u)}.
$$

The two reassociations at $r$ contribute the ratio $\omega(r,t,v)/\omega(r,w,u)$. For the right-module tensor product using $c_{Y,R}^{-1}$ take $c$ as displayed. For the tensor product using $c_{R,Y}$ substitute $c^{\mathrm{rev}}(a,b)=c(b,a)^{-1}$ in both crossing factors. [Formula](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L141) · [Right modules](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L151) · [Other crossing](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20170407_Davydov_Simmons_ThirdCohomology/Main.lean#L152)

<a id="paper-16"></a>

### 16. Davydov–Nikshych

[The Picard crossed module of a braided tensor category](https://arxiv.org/abs/1202.0061v1) · [Journal, pp. 1394, 1399, 1401–1402](https://msp.org/ant/2013/7-6/ant-v7-n6-p04-p.pdf) · [Review](ExpansionErrataReview.md#paper-16)

[Guide](../../papers/P20120201_Davydov_Nikshych_PicardCrossedModule/README.md) · [Lean reader](../../papers/P20120201_Davydov_Nikshych_PicardCrossedModule/Main.lean) · [Axiom checks](../../Tests/PicardCrossedModule.lean)

**Corollary 5.6 · Failure of uniqueness.** On $C_2^2$ put $q(x,y)=(-1)^{xy}$ and take the diagonal subgroup generated by $d=(1,1)$ with $\beta(d,d)=-1$. Identity and coordinate swap both satisfy the three tests of the corollary. Testing the additional condition of Remark 5.7 on $(1,0)$ and $d$ selects the swap. [Two solutions](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20120201_Davydov_Nikshych_PicardCrossedModule/Main.lean#L94)

**Example 5.16(iii) · Interchanged cases.** For a symmetric category with quadratic character $\varepsilon$ of order dividing two, the Picard group is $H^2(G^*,k^\times)$ if $\varepsilon$ is a square in $G^*$, and $H^2(G^*,k^\times)\times C_2$ otherwise. For the nontrivial sign on $C_2$ there are two solutions to Proposition 5.11. For the nontrivial sign on $C_4$ there is only one. [Corrected alternatives](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20120201_Davydov_Nikshych_PicardCrossedModule/Main.lean#L142)

**Proposition 5.18, (88) · Action on the radical.** On $G=C_3^2$ put $q(x,y)=\zeta^{x^2}$ with $\zeta$ a primitive cube root. The radical $R$ is the second factor. The map $f(u,v)=(v,v-u)$ has boundary $(x,y)\mapsto(x,y+2x)$, and $f(u,v)=(u,0)$ gives $(x,y)\mapsto(-x,y)$. Together these generate every isometry fixing $R$ pointwise. The cokernel therefore acts faithfully on $R$ although $\mathrm{Hom}(G/R,R)\cong C_3$. For the first map the inference from $fb(G)\subseteq R$ to $f(G^*)\subseteq R$ fails at $(0,1)$. [Witness](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20120201_Davydov_Nikshych_PicardCrossedModule/Main.lean#L184) · [Faithfulness](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20120201_Davydov_Nikshych_PicardCrossedModule/Main.lean#L182)

<a id="paper-17"></a>

### 17. Kong–Runkel

[Morita classes of algebras in modular tensor categories](https://arxiv.org/abs/0708.1897v2) · [Journal, p. 1556](https://www.sciencedirect.com/science/article/pii/S0001870808001928) · [Review](ExpansionErrataReview.md#paper-17)

[Guide](../../papers/P20070814_Kong_Runkel_MoritaClasses/README.md) · [Lean reader](../../papers/P20070814_Kong_Runkel_MoritaClasses/Main.lean) · [Axiom checks](../../Tests/FullCenterCriterion.lean)

**Proposition 2.7(i) · Missing nonzero hypothesis.** The unit and multiplication equations of §1 allow $A=0$. Its trace pairing $0\to0^\vee$ is invertible, and its full center is zero. Hence the multiplier $d$ in $\dim Z(A)=d\,\mathrm{Dim}(\mathcal C)$ is zero, contradicting $d\ge1$. Requiring $A\ne0$ makes the proof work because the identity of $A$ is then nonzero. This does not affect the simple-algebra theorem. [Zero algebra](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070814_Kong_Runkel_MoritaClasses/Main.lean#L178)

<a id="paper-21"></a>

### 21. McCurdy–Street

[What Separable Frobenius Monoidal Functors Preserve](https://arxiv.org/abs/0904.3449v4) · [arXiv v4](https://arxiv.org/pdf/0904.3449v4#page=11) · [Journal, pp. 44–45](https://cahierstgdc.com/wp-content/uploads/2016/05/McCURDY-STREET.pdf#page=16) · [Review](ExpansionErrataReview.md#paper-21)

[Guide](../../papers/P20090422_McCurdy_Street_FrobeniusInvariance/README.md) · [Lean reader](../../papers/P20090422_McCurdy_Street_FrobeniusInvariance/Main.lean) · [Axiom checks](../../Tests/FrobeniusInvariance.lean)

**Proposition 3.8 · Counterexample in sets.** On a two-element set let the idempotent and both weak Yang–Baxter operators reset any pair to $(0,0)$. Adjacent resets in either order reset all three entries, giving the weak identities. This operator is noninvertible. In a cartesian target the mixed Frobenius laws give both projections of the comparison composite, forcing it to be the identity. Separability gives the reverse composite. Conjugation therefore preserves invertibility, excluding the claimed realization even up to a change of coordinates. [Reset maps](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20090422_McCurdy_Street_FrobeniusInvariance/Main.lean#L51)

<a id="paper-23"></a>

### 23. Bruguières–Lack–Virelizier

[Hopf monads on monoidal categories](https://arxiv.org/abs/1003.1920v4) · [Journal, pp. 786–787](https://www.math.virelizier.com/sources/articles/Monoidal-monads.pdf#page=42) · [Review](ExpansionErrataReview.md#paper-23)

[Guide](../../papers/P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/README.md) · [Lean reader](../../papers/P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/Main.lean) · [Axiom checks](../../Tests/HopfAdjunctions.lean)

**§6.1, p. 33 of v4 and Theorem 6.4 · Counterexample to associativity.** In abelian groups take the coalgebra whose underlying module is free with basis $g,x$, $g$ grouplike and $\Delta x=g\otimes x+x\otimes g$. A square-zero map $D$ defines the coaction $m\mapsto g\otimes m+x\otimes Dm$. On $M=\mathbb Z^2$ use $D(a,b)=(2b,0)$. Give $N=\mathbb Z$ and $P=\mathbb Z/2$ zero differential. Cotensor is the kernel of $D_M\otimes1-1\otimes D_N$ for the corresponding pair. Tensoring with the coalgebra preserves the required equalizers by flatness, yet

$$
\#((M\square N)\square P)=2,\qquad
\#(M\square(N\square P))=4.
$$

The first cotensor selects the first coordinate. Tensoring $D$ with $\mathbb Z/2$ kills it in the other bracketing. No choice of equalizers can give an associator. Preserving the defining equalizers under tensoring on **both sides by arbitrary objects** suffices for the monoidal structure and the Hopf adjunction. [Sizes](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/Main.lean#L252) · [Associativity obstruction](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20100309_Bruguieres_Lack_Virelizier_HopfAdjunctions/Main.lean#L253)

<a id="paper-24"></a>

### 24. Bruguières–Virelizier

[The double of a Hopf monad](https://arxiv.org/abs/0812.2443v2) · [Journal, pp. 1265–1266](https://www.math.virelizier.com/sources/articles/Double-monad.pdf#page=41) · [Review](ExpansionErrataReview.md#paper-24)

[Guide](../../papers/P20081212_Bruguieres_Virelizier_HopfDouble/README.md) · [Lean reader](../../papers/P20081212_Bruguieres_Virelizier_HopfDouble/Main.lean) · [Axiom checks](../../Tests/HopfDouble.lean)

**Proposition 7.8 · Antipode subscript.** Put $Z=(Q\rtimes T)(Y)$. In the forward formula, $T({}^\vee a_Y)$ lands in $T({}^\vee T Z)$. The next arrow must be $s^l_Z$, as in the proof. The printed $s^l_Y$ has the wrong domain here. Keep $s^l_Y$ in the inverse formula. [Forward](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20081212_Bruguieres_Virelizier_HopfDouble/Main.lean#L373) · [Inverse](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20081212_Bruguieres_Virelizier_HopfDouble/Main.lean#L377)

<a id="paper-25"></a>

### 25. Bruguières–Natale

[Exact sequences of tensor categories](https://arxiv.org/abs/1006.0569v1) · [Journal, IMRN](https://ri.conicet.gov.ar/server/api/core/bitstreams/00aef0d0-2138-457c-af32-3e0e88e32ef9/content) · [Review](ExpansionErrataReview.md#paper-25)

[Guide](../../papers/P20100603_Bruguieres_Natale_ExactSequences/README.md) · [Lean reader](../../papers/P20100603_Bruguieres_Natale_ExactSequences/Main.lean) · [Axiom checks](../../Tests/TensorExactSequences.lean)

**Theorem 1.1 (v1 Theorem 0.1) · Dimension hypothesis.** The paper distinguishes global dimension and FP dimension in §7.1. The Deligne product of Fibonacci and its Galois conjugate has global dimension $5$, the product of $(5+\sqrt5)/2$ and $(5-\sqrt5)/2$. Its FP dimension $((5+\sqrt5)/2)^2$ is nonintegral, excluding any finite-group representation category. The odd square-free hypothesis must use FP dimension, as in the proof. The conclusion is a tensor equivalence. [Dimension-five example](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20100603_Bruguieres_Natale_ExactSequences/Main.lean#L140)

**Lemma 6.12 and Proposition 6.15 (v1 Lemma 5.12 and Proposition 5.15) · Missing dual.** With $H$ the induced coend, use grouplikes of $H^*$. For $\mathrm{Rep}(G)\to\mathrm{Vec}$ the coend is $k^G$. The central algebra has $|G|$ automorphisms given by right translations, whereas $G(k^G)$ consists of linear characters. For $S_3$ over $\mathbb C$ these counts are six and two. For $C_2$ over $\mathbb F_2$ they are two and one. The claimed injection into $G(H)$ is impossible in either case. [Two-element action](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20100603_Bruguieres_Natale_ExactSequences/Main.lean#L222)

<a id="paper-40"></a>

### 40. Turaev–Vainerman

[The Tambara-Yamagami categories and 3-manifold invariants](https://arxiv.org/abs/1009.1798v2) · [Journal, p. 141](https://ems.press/content/serial-article-files/44229#page=11) · [Review](ExpansionErrataReview.md#paper-40)

[Guide](../../papers/P20100909_Turaev_Vainerman_LensSpaces/README.md) · [Lean reader](../../papers/P20100909_Turaev_Vainerman_LensSpaces/Main.lean) · [Axiom checks](../../Tests/TambaraYamagamiLens.lean)

**Remark 2.2(iii) · Reversed vanishing test.** At $k=1$ the zero element has $q(0)=1$ for every refinement, while the second indicator is nonzero. For a fixed refinement $q$ the degree-$2k$ indicator of the duality simple vanishes exactly when **some** $a\in A_k$ has $q(a)^k\ne1$. Here $A_k$ is the subgroup killed by $k$. The equality in the printed test has the wrong sense. [Degree two](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20100909_Turaev_Vainerman_LensSpaces/Main.lean#L220) · [Correct criterion](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20100909_Turaev_Vainerman_LensSpaces/Main.lean#L219)

<a id="paper-41"></a>

### 41. Etingof–Rowell–Witherspoon

[Braid group representations from twisted quantum doubles of finite groups](https://arxiv.org/abs/math/0703274v1) · [Journal, pp. 36–37](https://msp.org/pjm/2008/234-1/pjm-v234-n1-p03-p.pdf#page=6) · [Review](ExpansionErrataReview.md#paper-41)

[Guide](../../papers/P20070309_Etingof_Rowell_Witherspoon_BraidImages/README.md) · [Lean reader](../../papers/P20070309_Etingof_Rowell_Witherspoon_BraidImages/Main.lean) · [Axiom checks](../../Tests/TwistedBraidImages.lean)

**Theorem 4.2 · Endpoint of the stronger monomial bound.** For $G=1$ the prescribed monomial group $G(1,1,1)$ and all its subquotients are trivial. On two strands with $V=k^2$, the flip exchanges $e_1\otimes e_2$ and $e_2\otimes e_1$. Restrict the stated bound to $|G|>1$. For the trivial group the action factors through $S_n$, so finiteness still holds. [Trivial group](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070309_Etingof_Rowell_Witherspoon_BraidImages/Main.lean#L56) · [Permutation](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20070309_Etingof_Rowell_Witherspoon_BraidImages/Main.lean#L17)

<a id="paper-46"></a>

### 46. Natale

[On weakly group-theoretical non-degenerate braided fusion categories](https://arxiv.org/abs/1301.6078v1) · [Journal, pp. 1057–1059](https://ems.press/content/serial-article-files/30590?nt=1#page=15) · [Review](ExpansionErrataReview.md#paper-46)

[Guide](../../papers/P20130125_Natale_WeakWitt/README.md) · [Lean reader](../../papers/P20130125_Natale_WeakWitt/Main.lean) · [Axiom checks](../../Tests/NataleWeakWitt.lean)

**Proofs of Theorems 8.1 and 8.2 · Two omitted squares.** A dimension fails to have the form $p^a q^b c$ with $c$ square-free exactly when at least three distinct primes occur with exponent at least two. Below 1800 this gives $30^2$ and $42^2$. Among odd dimensions below 33075 it gives $105^2$ and $165^2$. The proofs omit $42^2=1764$ and $165^2=27225$, respectively. The [solvability argument](ExpansionErrataReview.md#paper-46) covers both, so the conclusions stand. [Arithmetic split](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20130125_Natale_WeakWitt/Main.lean#L71) · [First bound](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20130125_Natale_WeakWitt/Main.lean#L78) · [Odd bound](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20130125_Natale_WeakWitt/Main.lean#L80)

<a id="paper-48"></a>

### 48. Ng et al.

[Higher central charges and Witt groups](https://arxiv.org/abs/2002.03570v3) · [Journal, p. 19](https://par.nsf.gov/servlets/purl/10321474#page=19) · [Review](ExpansionErrataReview.md#paper-48)

[Guide](../../papers/P20200210_NgEtAl_Signatures/README.md) · [Lean reader](../../papers/P20200210_NgEtAl_Signatures/Main.lean) · [Axiom checks](../../Tests/HigherChargeSignatures.lean)

**Remark 4.7 · Missing normalization.** Take the charge and its cube root both equal to $-1$ and the sign function constantly $-1$. Its transform is constantly one, as for the identity pair. Requiring the sign at the identity to equal $+1$ gives injectivity. Categorical signatures already satisfy this condition. [Collision](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20200210_NgEtAl_Signatures/Main.lean#L64) · [Normalized domain](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20200210_NgEtAl_Signatures/Main.lean#L65)

<a id="paper-49"></a>

### 49. Schopieray

[Norm, trace, and formal codegrees of fusion categories](https://arxiv.org/abs/2005.13760v1) · [Journal, §4.2](https://www.sciencedirect.com/science/article/pii/S0021869320305378) · [Review](ExpansionErrataReview.md#paper-49)

[Guide](../../papers/P20200528_Schopieray_FormalCodegrees/README.md) · [Lean reader](../../papers/P20200528_Schopieray_FormalCodegrees/Main.lean) · [Axiom checks](../../Tests/SchopierayFormalCodegrees.lean)

**Proposition 4.11 · Norm-one endpoint.** In $\mathrm{Vec}$ the formal codegree is 1, of degree one and norm one. Its norm has no prime divisor, so the existential claim fails. Exclude norm one in the proposition. The square-free norm degree bound of Corollary 4.12 holds at this endpoint as well. [Prime multiplicity](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20200528_Schopieray_FormalCodegrees/Main.lean#L65) · [Degree bound](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20200528_Schopieray_FormalCodegrees/Main.lean#L66)

<a id="paper-50"></a>

### 50. Ng–Wang–Zhang

[Modular categories with transitive Galois actions](https://arxiv.org/abs/2007.01366v3) · [Journal, p. 1303](https://par.nsf.gov/servlets/purl/10384010#page=33) · [Review](ExpansionErrataReview.md#paper-50)

[Guide](../../papers/P20200702_Ng_Wang_Zhang_Transitive/README.md) · [Lean reader](../../papers/P20200702_Ng_Wang_Zhang_Transitive/Main.lean) · [Axiom checks](../../Tests/TransitiveModular.lean)

**Theorem 7.6(ii) · Repeated subscript.** The displayed inequality compares $d_{\hat\mu}^2$ with itself. For distinct labels $\hat\sigma,\hat\mu$ in the reduced set of fermion orbits it should read $d_{\hat\sigma}^2\ne d_{\hat\mu}^2$. In the full label set the two members of each orbit have equal squared dimension. [Orbit comparison](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20200702_Ng_Wang_Zhang_Transitive/Main.lean#L184) · [Integrality](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20200702_Ng_Wang_Zhang_Transitive/Main.lean#L191)

## Unresolved proof gaps

In [paper 5](#gap-5) the equality argument fails. In [paper 36](#paper-36) the scope of a cited theorem remains unverified. Neither conclusion has been disproved in this review.

<a id="gap-5"></a>

### 5. Dong–Schopieray · Commutativity

[Near-integral fusion, Proposition 4.4, pp. 18–19](https://arxiv.org/pdf/2407.15955v1#page=18) · [Review and pointed case](ExpansionErrataReview.md#paper-5) · [Paper resources](#paper-5)

**Does irrational FP dimension force commutative fusion rules?** Let $N$ be the FP dimension of the complement and write $\kappa=kN$ as in Lemma 4.3. For the complement’s irreducible representations put $m_\varphi=\dim\varphi$ and $g_\varphi=N/f_\varphi$, where $f_\varphi$ is the formal codegree. The [formal codegree identity and induction multiplicities](https://arxiv.org/pdf/1309.4822#page=5) give the first equality below. The second follows by subtraction.

$$
\sum_\varphi m_\varphi g_\varphi=N,\qquad
N-\sum_\varphi g_\varphi=\sum_\varphi(m_\varphi-1)g_\varphi.
$$

Thus the weighted sum in (23) already gives $kN$ for arbitrary multiplicities. Equality in (25) cannot show that the deficit in the second identity vanishes. That would require every $m_\varphi=1$, precisely the missing commutativity step. A separate multiplicity argument settles pointed complements. The review leaves the nonpointed case unresolved. [All-rank conditional result](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P20240722_Dong_Schopieray_NearIntegral/Main.lean#L841)

<a id="paper-36"></a>

### 36. Etingof–Gelaki · Antipode order

[On the exponent of finite-dimensional Hopf algebras](https://arxiv.org/abs/math/9812151v2) · [Journal, pp. 131, 136](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806606881747529729-1806606881747529729-70feea581116ae670fefb91e58150b01.pdf#page=6) · [Review](ExpansionErrataReview.md#paper-36)

[Guide](../../papers/P19981228_Etingof_Gelaki_HopfExponent/README.md) · [Lean reader](../../papers/P19981228_Etingof_Gelaki_HopfExponent/Main.lean) · [Axiom checks](../../Tests/HopfExponent.lean)

**Corollary 4.4 · Does the braided antipode bound hold in positive characteristic?** Let $H$ be a semisimple and cosemisimple Hopf algebra over a field $k$. The corollary takes $B$ to be a finite-dimensional semisimple Hopf algebra in Yetter–Drinfeld modules over $H$. It asserts that the order of $S_B$ divides $2(\dim H)^3$. The introduction also assumes $B$ cosemisimple. The review could not verify the full hypotheses of the cited [Kashina, Theorem 6](https://doi.org/10.1080/00927879908826492).

Taking $H=k$ would give $S_B^2=1$ for every finite-dimensional semisimple ordinary Hopf algebra over the field. Conversely, that involutivity assertion applied to the bosonization $B\#H$ yields the bound. The argument works in characteristic zero and when $B$ is also cosemisimple. The question is whether semisimplicity alone suffices for $B$ in positive characteristic. [Conditional bound](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P19981228_Etingof_Gelaki_HopfExponent/Main.lean#L225) · [Equivalence](https://github.com/shencebebetterme/CatLib/blob/eed035e842807d76a8fb356ea8e9cd0240831fb8/papers/P19981228_Etingof_Gelaki_HopfExponent/Main.lean#L231)
