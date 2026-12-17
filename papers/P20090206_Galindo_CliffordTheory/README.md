# Clifford theory for tensor categories

César Galindo · [arXiv:0902.1088v2](https://arxiv.org/abs/0902.1088v2) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/CliffordTheory.lean)

## Theorem 1.5

Let $C$ be a fusion category over an algebraically closed field, graded faithfully by $G$. Let $M$ be a nonzero indecomposable finite semisimple linear module category. Fix a simple object $i$ in $M$ and let $N$ be the component it generates under $C_1$.

* [`class_pretransitive`](../../CatLib/FusionCategory/Grading/CliffordTheory.lean) proves transitivity on module equivalence classes of the simple neutral submodules of $M$. The action sends $[N]$ to $[C_g ⊠_{C_1} N]$.
* [`clifford`](../../CatLib/FusionCategory/Grading/CliffordComparison.lean) takes $H$ to be the stabilizer of $[N]$. The sum of the translates by $H$ is an indecomposable $C_H$-module $M_N$. The action $(X,n) ↦ X ⊙ n$ realizes $M$ as $C ⊠_{C_H} M_N$. The left action comparisons are the original module associators. `cliffordComparison` compares this realization with another universal pairing carrying the compatible outer action, in matching universes.

The paper assumes a strong grading and allows more general abelian categories. The semisimple proof works for faithful gradings because a retract suffices for the extension of balanced functors. [Lemma 3.1](../../CatLib/FusionCategory/Grading/Strong.lean) separately characterizes strong gradings by invertibles in every degree, using finite sums of products in the definition.

## The two stabilizers

A simple submodule is specified by a minimal nonempty stable support of simples. `simpleActionOrbit.minimal_iff` identifies these supports with single orbits. The relation `Translates g i j` asks for a degree-$g$ object whose action on $i$ surjects onto $j$. At degree one it detects the [actual neutral component](../../CatLib/FusionCategory/Grading/ModuleOrbits.lean). Its stabilizer is `inertia`.

Two distinct supports can give equivalent module categories. [Proposition 4.2 for simple submodules](../../CatLib/FusionCategory/Grading/TranslatedProduct.lean) identifies each translate with a relative product. [Transport of the left action](../../CatLib/TensorCategory/Module/LeftProductComparison.lean) shows that equivalent inputs yield equivalent translates. This proves Corollary 4.3. The theorem `inertia_le` relates the two stabilizers.

## Induction

[Subgroup orbits](../../CatLib/FusionCategory/Grading/SubgroupOrbits.lean) give a proof for any subgroup containing `inertia`. If a degree-$g$ map joins simples in the orbit of $H$, translating both ends back to $i$ puts $y^{-1}gx$ in `inertia` for some $x,y ∈ H$. Therefore $g ∈ H$, and every ambient internal Hom between objects of this submodule belongs to $C_H$.

[Module induction](../../CatLib/FusionCategory/ModuleInduction.lean) then computes the maps between pairs using $\mathrm{Hom}(X,Y ⊗ [n,q])$. [Evaluation and balancing](../../CatLib/TensorCategory/Module/RelativeDeligneEvaluation.lean) give the universal property for balanced right exact linear functors and transformations. The epimorphism $[i,m] ⊙ i → m$ splits and supplies retract density.

The reader focuses on the main Clifford theorem. It leaves the general transitive-set graded functor classification in Theorem 3.8 and the applications to crossed products and equivariantizations in §5 outside its scope.
