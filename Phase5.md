# Pointed and group-theoretical fusion categories

Take a finite group $G$ and an algebraically closed field $k$ of characteristic zero for the classification statements. On homogeneous vectors of degrees $a,b,c$ the associator multiplies by $\omega(a,b,c)$ while rebracketing to the right. Change of cocycle works over any field and also for infinite groups. The unitary modular data and $SU(2)$ construction use complex coefficients.

## Dependencies and target statements

| Target | Prerequisites | Mathematical statement |
| --- | --- | --- |
| Change of cocycle | Graded convolution and the inhomogeneous differential | If $\omega=\eta\,\delta j$, the identity functor $\mathrm{Vec}_G^\omega\to\mathrm{Vec}_G^\eta$ is strong monoidal with tensorator $j(a,b)$ and unit map $j(1,1)^{-1}$. |
| Pointed classification | Simple invertibles, scalar endomorphisms, change of cocycle | Every pointed fusion category is equivalent to $\mathrm{Vec}_G^\omega$. Two models are linearly tensor equivalent exactly when a group isomorphism $f:G\to H$ satisfies $[\omega]=f^*[\eta]$. |
| Indecomposable module categories | Action on simples, module pentagon, algebra reconstruction | A finite transitive $G$-set $X$ carries scalars satisfying $m(gh,l,x)m(g,h,lx)=\omega(g,h,l)m(g,hl,x)m(h,l,x)$. Classify pairs up to equivariant bijections and change of lineator. The stabilizer $H$ at a basepoint carries a trivialization of the restricted cocycle. |
| Group-theoretical categories | Subgroup algebra, bimodules, Morita duality | For normalized data with $d\psi=(\omega\vert_H)^{-1}$, the algebra $A=\bigoplus_{h\in H}k_h$ has product $e_g e_h=\psi(g,h)e_{gh}$. Its bimodules with tensor $\otimes_A$ give $\mathcal C(G,\omega,H,\psi)$. All group-theoretical fusion categories arise up to tensor equivalence. |
| Twisted double | Conjugation action groupoid, transgressed cocycle | Construct the DPR algebra on $\delta_g\otimes x$ and its quasi-Hopf structure and universal $R$-matrix for normalized $\omega$. |
| Center equivalence | Half-braidings on homogeneous lines, DPR representations | Evaluation and reconstruction of the half-braiding give $Z(\mathrm{Vec}_G^\omega)\simeq_{\mathrm{br}}\mathrm{Rep}(D^\omega(G))$. |
| Double simples | Orbits and projective induction | For each conjugacy representative $g$, simples supported on its class correspond to irreducible projective representations of $C_G(g)$ with multiplier $\omega(g,x,y)\omega(x,y,g)/\omega(x,g,y)$ in the DPR convention. |
| Double modular data | Character theory, canonical ribbon structure, Verlinde formula | For $([g],\pi)$ the dimension is $\lvert[g]\rvert\dim\pi$ and the twist is $\mathrm{tr}\,\pi(g)/\dim\pi$. Compute normalized $S$ by tracing the double crossing on commuting degree pairs, with $S_{00}=1/\lvert G\rvert$, and obtain fusion coefficients by Verlinde. |
| Fusion subcategories | Double simples and their centralization | Classify by pairs $K,H$ of elementwise commuting normal subgroups and a $G$-invariant $\omega$-bicharacter on $K\times H$. |
| Lagrangian algebras | Module-category classification, full centers | Full centers of the subgroup algebras give all connected étale Lagrangian algebras. Their algebra isomorphism classes correspond to the module-category equivalence classes. |
| Tambara–Yamagami classification | Associator normal form, pentagon, categorical reconstruction | With noninvertible simple $m$ and $m^2=\bigoplus_{a\in A}a$, tensor equivalence classes correspond to finite abelian $A$, symmetric nondegenerate bicharacters $\chi$, and $\tau^2=\lvert A\rvert^{-1}$, up to isometry preserving $\tau$. |
| $SU(2)_l$ | Root-of-unity tilting or Temperley–Lieb quotient, ribbon trace | For each $l\geq1$, construct the complex MTC at $q=e^{\pi i/(l+2)}$. Its simples are $0,\ldots,l$ with truncated Clebsch–Gordan fusion and normalized $S_{ij}=\sqrt{2/(l+2)}\sin((i+1)(j+1)\pi/(l+2))$. |

## Formalized results

The change-of-cocycle theorem is implemented in `CatLib.Models.GradedVec.Twist.Cohomology`.
It uses Mathlib's third group cohomology with trivial coefficients. The grading group is recovered in
`CatLib.Models.GradedVec.Twist.GradingGroup`. A tensor equivalence of two models induces a group isomorphism. For fixed labels, equivalence preserving the degree of every line is equivalent to equality in third cohomology, over any field and for any group. Each third cohomology class gives a model, and different cocycle representatives give linearly tensor equivalent categories.

For an arbitrary pointed fusion category over an algebraically closed field, `PointedFusionCategory.exists_gradedPresentation` constructs the finite grading group, a linear equivalence via graded multiplicity spaces, and natural unit and tensor comparisons. The pentagon on homogeneous lines determines a cocycle. After correcting the unit comparison, `PointedFusionCategory.exists_twistedGradedEquivalence` gives the strong monoidal equivalence to the original category. For the graded models, uniqueness up to arbitrary group relabeling is proved by `TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass`.

For module categories, the lines act on the simple classes and indecomposability is equivalent to transitivity. Fix a simple $i$ and put $H=\mathrm{Stab}(i)$. Every nonzero homogeneous endomorphism of $i$ evaluates to an isomorphism, so the products of its homogeneous basis elements are nonzero. The theorem `TwistedGradedVec.exists_twistedSubgroupModuleEquivalence` identifies the module category with right modules over $k_\psi[H]$, where $e_a e_b=\psi(a,b)e_{ab}$ and the unit is $\psi(1,1)^{-1}e_1$. Such cochains exist precisely when $[\omega|_H]=0$. The cosets $gH$ label the simple classes via $[k_g\cdot i]$. Module equivalences preserve this action, so arbitrary basepoints give conjugate stabilizers. For a fixed subgroup, two algebra models are isomorphic exactly when $\psi(a,b)s(ab)=s(a)s(b)\phi(a,b)$ for a cochain $s:H\to k^\times$. Conversely, every admissible pair gives an indecomposable semisimple module category. The regular module is simple and has stabilizer exactly $H$. All simples are the free lines $k_g\otimes k_\psi[H]$, with isomorphism classes indexed by $G/H$. The explicit cochain transformation under change of basepoint remains open.

For group-theoretical categories, the algebra $A=k_\psi[H]$ is separable over an algebraically closed field of characteristic zero. The category $\mathcal C(G,\omega,H,\psi)$ has actual $A$-bimodules as objects, tensor product $\otimes_A$, and unit the regular bimodule. The Eilenberg–Watts functor $P\mapsto (-\otimes_A P)$ identifies its reversed tensor category with the dual of the right module category. This supplies a fusion structure and a braided equivalence of its center with $Z(\mathrm{Vec}_G^\omega)$. Conversely, `IsGroupTheoreticalFusion.exists_bimodulePresentation` recovers subgroup data and a linear tensor equivalence to this bimodule category for every group-theoretical fusion category. The rows beginning with the twisted double remain targets.

## Sources

The cocycle and module conventions follow [EGNO, *Tensor Categories*, §§2.6 and 7.4](https://math.mit.edu/~etingof/egnobookfinal.pdf).
For subgroup algebras and module categories see [Ostrik](https://arxiv.org/abs/math/0202130).
The double subcategory and Lagrangian algebra classifications are given by [Naidu, Nikshych and Witherspoon](https://arxiv.org/abs/0810.0032) and [Davydov and Simmons](https://arxiv.org/abs/1603.04650).
