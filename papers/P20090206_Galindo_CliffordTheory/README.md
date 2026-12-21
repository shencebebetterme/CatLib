# Clifford theory for tensor categories

César Galindo · [arXiv:0902.1088v2](https://arxiv.org/abs/0902.1088v2) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/CliffordTheory.lean)

## Abelian module categories over arbitrary fields

[UnitFactor](../../CatLib/TensorCategory/Grading/Clifford/UnitFactor.lean) proves that Definition 1.3 is equivalent to finding $U_g,V_g$ of degrees $g,g^{-1}$ with $U_g ⊗ V_g ≅ 1$. The proof uses the one-dimensional endomorphism space of the unit. This is all the forward argument of Lemma 3.1 gives directly. The stronger condition in the abstract, a two-sided inverse in each degree, is called `TensorGrading.Crossed`.

[Bicyclic.counterexample](../../CatLib/Models/GradedVec/StrongCounterexample.lean) disproves the forward implication of [Lemma 3.1](https://arxiv.org/pdf/0902.1088v2#page=10) with the paper’s nonrigid definition of a tensor category. Take finite-dimensional spaces graded by the bicyclic monoid $⟨p,q ∣ pq=1⟩$ and coarsen to parity with $p,q$ odd. The two odd lines factor the unit, so the grading satisfies Definition 1.3. An invertible object must be a line in an invertible monoid degree. The only monoid unit is the identity, which is even. This works over any field.

[Translation](../../CatLib/TensorCategory/Grading/Clifford/Translation.lean) and [Transitivity](../../CatLib/TensorCategory/Grading/Clifford/Transitivity.lean) prove the group action and transitivity on actual simple neutral submodules using Definition 1.3. Submodules here are stable full replete subcategories closed under finite sums and subquotients, the closure used for sums in §4. If “Serre” in Definition 1.1 requires extension closure as well, simplicity against those subcategories alone is a weaker hypothesis.

[StrongProduct](../../CatLib/TensorCategory/Grading/Clifford/StrongProduct.lean) proves Theorem 3.8(1) directly from Definition 1.3. On a summand of degree $gx$, extend a balanced functor $B$ by $m ↦ B(U_g,V_g ⊙ m)$. The [comparison](../../CatLib/TensorCategory/Module/FreeBalanced/SplitProduct.lean) uses balancing to move $V_g$ across and cancels $U_g ⊗ V_g$. The [two-sided specialization](../../CatLib/TensorCategory/Grading/Clifford/Product.lean) also identifies free generators. The canonical action realizes the balanced product for every transitive grading set, with no finiteness restriction on the group. Its universal property covers bilinear functors and their balanced transformations into any linear category with finite direct sums.

[ExactProduct](../../CatLib/TensorCategory/Grading/Clifford/ExactProduct.lean) gives the relative Deligne product as well. Projection onto each summand is both adjoints of the inclusion. [Exactness detection](../../CatLib/CategoryTheory/Abelian/Topologizing/Exact.lean) uses the finite support of each individual object to check kernels and cokernels on the summands.

### Theorem 1.5

* [TranslateProduct](../../CatLib/TensorCategory/Grading/Clifford/TranslateProduct.lean) proves Proposition 4.2 for the translate of any neutral submodule using both bilinear and right exact balanced functors. The left constraints are those of the ambient action. [Transport](../../CatLib/TensorCategory/Grading/Clifford/Transport.lean) proves Corollary 4.3 by changing the second input of the relative product along a module equivalence.
* [Classes](../../CatLib/TensorCategory/Grading/Clifford/Classes.lean) constructs the action on the quotient by neutral module equivalence and proves transitivity. The subgroup $H$ fixes the equivalence class. The summand at this class is exactly the sum of translates by $H$.
* [Theorem](../../CatLib/TensorCategory/Grading/Clifford/Theorem.lean) identifies $C_H$ by vanishing of all projectors outside $H$, proves simplicity of the summand and realizes induction by the original action. The proof uses additive linear actions, right exact in both variables and preserving monomorphisms in the module variable. The field is arbitrary. Neither rigidity nor a bound on the grading group is required.

## Theorem 1.5 for fusion categories

Let $C$ be a fusion category over an algebraically closed field, graded faithfully by $G$. Let $M$ be a nonzero indecomposable finite semisimple linear module category. Fix a simple object $i$ in $M$ and let $N$ be the component it generates under $C_1$.

* [`class_pretransitive`](../../CatLib/FusionCategory/Grading/CliffordTheory.lean) proves transitivity on module equivalence classes of the simple neutral submodules of $M$. The action sends $[N]$ to $[C_g ⊠_{C_1} N]$.
* [`clifford`](../../CatLib/FusionCategory/Grading/CliffordComparison.lean) takes $H$ to be the stabilizer of $[N]$. The sum of the translates by $H$ is an indecomposable $C_H$-module $M_N$. The action $(X,n) ↦ X ⊙ n$ realizes $M$ as $C ⊠_{C_H} M_N$. The left action comparisons are the original module associators. `cliffordComparison` compares this realization with another universal pairing carrying the compatible outer action, in matching universes.

The paper assumes a strong grading and allows more general abelian categories. The semisimple proof works for faithful gradings because a retract suffices for the extension of balanced functors. [Lemma 3.1 for fusion categories](../../CatLib/FusionCategory/Grading/Strong.lean) characterizes strong gradings by invertibles in every degree, using finite sums of products in the definition.

## The two stabilizers

A simple submodule is specified by a minimal nonempty stable support of simples. `simpleActionOrbit.minimal_iff` identifies these supports with single orbits. The relation `Translates g i j` asks for a degree-$g$ object whose action on $i$ surjects onto $j$. At degree one it detects the [actual neutral component](../../CatLib/FusionCategory/Grading/ModuleOrbits.lean). Its stabilizer is `inertia`.

Two distinct supports can give equivalent module categories. [Proposition 4.2 for simple submodules](../../CatLib/FusionCategory/Grading/TranslatedProduct.lean) identifies each translate with a relative product. [Transport of the left action](../../CatLib/TensorCategory/Module/LeftProductComparison.lean) shows that equivalent inputs yield equivalent translates. This proves Corollary 4.3. The theorem `inertia_le` relates the two stabilizers.

## Induction

[Subgroup orbits](../../CatLib/FusionCategory/Grading/SubgroupOrbits.lean) give a proof for any subgroup containing `inertia`. If a degree-$g$ map joins simples in the orbit of $H$, translating both ends back to $i$ puts $y^{-1}gx$ in `inertia` for some $x,y ∈ H$. Therefore $g ∈ H$, and every ambient internal Hom between objects of this submodule belongs to $C_H$.

[Module induction](../../CatLib/FusionCategory/ModuleInduction.lean) then computes the maps between pairs using $\mathrm{Hom}(X,Y ⊗ [n,q])$. [Evaluation and balancing](../../CatLib/TensorCategory/Module/RelativeDeligneEvaluation.lean) give the universal property for balanced right exact linear functors and transformations. The epimorphism $[i,m] ⊙ i → m$ splits and supplies retract density.

## Graded functors

[Theorem 3.8(2)](../../CatLib/TensorCategory/Grading/Clifford/Functors.lean) gives an equivalence of categories by restriction to one component of a transitive grading. The source consists of exact graded module functors and their module transformations. The target uses the stabilizer subcategory acting on the two chosen components. The two module categories can live in different universes.

The inverse extends the given functor by the balanced product and checks exactness on each component. Evaluation at the tensor unit recovers the original functor with its stabilizer action. The same balancing argument extends transformations uniquely. `GradedModule.classes` and `classes_apply` give the induced bijection on isomorphism classes and identify it with restriction. The applications in §5 remain outside this reader.
