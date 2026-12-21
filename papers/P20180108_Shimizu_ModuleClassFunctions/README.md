# Further results on the structure of (co)ends in finite tensor categories

Kenichi Shimizu · [arXiv:1801.02493v2](https://arxiv.org/abs/1801.02493v2) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/ModuleClassFunctions.lean)

Write C for the finite tensor category, M for its finite linear left module category and D for the module dual. CatLib places the outer functor on the left in D. The central action J therefore reverses the braiding. Exactness of M means that acting by a projective yields projective objects. The results using transitivity and the subcategory filtration use a common hom universe and an algebraically closed field.

## The action end and Morita duality

* [Adjunction](../../CatLib/TensorCategory/Module/ActionEnd/Adjunction.lean) constructs the right adjoint of the action even on the full endofunctor category. [End](../../CatLib/TensorCategory/Module/ActionEnd/End.lean) proves Theorem 3.4 with a limiting wedge whose legs transpose the counit. [Projectives](../../CatLib/TensorCategory/Module/ActionEnd/Projectives.lean), [Dominance](../../CatLib/TensorCategory/Module/ActionEnd/Dominance.lean) and [Projection](../../CatLib/TensorCategory/Module/ActionEnd/Projection.lean) give the projective criterion in the forward direction of Lemma 3.2, preservation of epis and finite limits, and faithfulness under transitivity.
* [Coend](../../CatLib/TensorCategory/Module/ActionEnd/Coend.lean) constructs the internal coHom and the left adjoint of the action. The unit transposes to the universal cowedge of Theorem 3.5. [LeftExactness](../../CatLib/TensorCategory/Module/ActionEnd/LeftExactness.lean) proves exactness for exact modules and faithfulness under indecomposability. The proof uses the [dual of the representable functor](../../CatLib/CategoryTheory/Abelian/ProbeInjective.lean) and the [quasi-Frobenius property of Rex](../../CatLib/CategoryTheory/Abelian/FrobeniusRex.lean). Every right exact endofunctor embeds in a projective which splits off an action functor under the transitivity hypothesis.
* [Lift](../../CatLib/TensorCategory/Module/ActionEnd/Lift.lean) and [Morita](../../CatLib/TensorCategory/Module/ActionEnd/Morita.lean) prove Theorems 3.11 and 3.14 by lifting the adjunction through a relative center. Applying J to the lifted end gives central induction in D. [Algebra](../../CatLib/TensorCategory/Module/ActionEnd/Algebra.lean) treats the whole module category in Theorem 4.9.
* [Reflector](../../CatLib/TensorCategory/Module/ActionEnd/Reflector.lean) constructs the largest quotient in a full subcategory closed under subquotients and finite sums. [Idempotent](../../CatLib/TensorCategory/Module/ActionEnd/Idempotent.lean) equips the reflector with its quotient monad. [Subcategory](../../CatLib/TensorCategory/Module/ActionEnd/Subcategory.lean) gives the limiting wedge in (4.5) and the projection identity (4.8). [Order](../../CatLib/TensorCategory/Module/ActionEnd/Order.lean) and [Reflection](../../CatLib/TensorCategory/Module/ActionEnd/Reflection.lean) prove Theorem 4.6. In an indecomposable exact module, a factorization of the quotient maps forces kernel inclusions on each projective cover. A presentation by finite sums of these covers recovers the subcategory inclusion.
* Theorem 4.9 holds for every module full subcategory of Definition 4.8. [StableReflector](../../CatLib/TensorCategory/Module/ActionEnd/StableReflector.lean) constructs the module structure on the reflector τ and lifts the quotient monad to the module dual. [CentralQuotient](../../CatLib/TensorCategory/Module/ActionEnd/CentralQuotient.lean) proves the centrality equation after inserting the epimorphic unit of τ. Induction then gives a commutative algebra in the center. [StableAlgebra](../../CatLib/TensorCategory/Module/ActionEnd/StableAlgebra.lean) compares the counits, unit, multiplication and restriction map with the end over the subcategory. Neither exactness nor indecomposability is needed here.

## Class functions

[ClassFunctions](../../CatLib/TensorCategory/Module/ActionEnd/ClassFunctions.lean) proves Lemma 5.3 and Theorems 5.4 and 5.12. Write A for the module adjoint and B for the central induction of the tensor unit of C. The following descriptions distinguish the two spaces arising from the same module category.

| Space | Model in the center of C |
| --- | --- |
| CF(M) | Hom(A,B), with End(B) acting by postcomposition |
| CF(D) | End(A), with multiplication given by composition |

The module equivalence transports (5.1) to composition in the dual center. [Fusion](../../CatLib/TensorCategory/Module/ActionEnd/Fusion.lean) and [Multiplicity](../../CatLib/TensorCategory/Module/ActionEnd/Multiplicity.lean) prove Corollaries 5.13 and 5.14 over an algebraically closed field of characteristic zero for an indecomposable nonzero finite semisimple module and a pivot on the dual. The ordinary Grothendieck ring of D is commutative exactly when A is multiplicity-free.

## Characters

[RelativeSerre](../../CatLib/TensorCategory/Module/ActionEnd/RelativeSerre.lean) constructs the relative Serre functor of an exact module category by evaluating the right adjoint of each internal Hom functor at the unit. [SerreNaturality](../../CatLib/TensorCategory/Module/ActionEnd/SerreNaturality.lean) proves both naturality squares of (5.2) as morphism equalities. [SerreLineator](../../CatLib/TensorCategory/Module/ActionEnd/SerreLineator.lean) constructs the twisted comparison in (5.3) by Yoneda and computes its pairing with arbitrary generalized elements. This proves the compatibility used in the character argument. The full bimodule coherence and uniqueness statement recalled from FSS is outside this comparison.

[Serre](../../CatLib/TensorCategory/Module/ActionEnd/Serre.lean) derives cyclicity, nondegeneracy and the character formula (5.6) from a natural trivialization. With a pivot of the base and equation (5.4), `Serre.pivotal_trace` gives partial trace compatibility for the constructed functor.

[Trace](../../CatLib/TensorCategory/Module/ActionEnd/Trace.lean) proves Lemma 5.10 by splitting the sequence after acting by a projective parameter. [Tensor](../../CatLib/TensorCategory/Module/ActionEnd/Tensor.lean) proves Lemma 5.9 using equivariance of evaluation. [SimpleProbes](../../CatLib/TensorCategory/Module/ActionEnd/SimpleProbes.lean) and [Characters](../../CatLib/TensorCategory/Module/ActionEnd/Characters.lean) prove Theorem 5.11 and injectivity on the scalar extension of the Grothendieck group over a splitting field. [FirstLayer](../../CatLib/TensorCategory/Module/ActionEnd/FirstLayer.lean) and [Span](../../CatLib/TensorCategory/Module/ActionEnd/Span.lean) identify the first layer of the filtration with (6.17) and prove that it is spanned by the irreducible characters when the relative Serre functor is trivialized.

## Symmetric forms and Hochschild groups

Write U for the right adjoint of the action. [SecondAdjoint](../../CatLib/TensorCategory/Module/ActionEnd/SecondAdjoint.lean) constructs its right adjoint V and proves both functors exact. In particular, U preserves projectives even when the module category decomposes. The argument uses the Frobenius property of the category of right exact linear endofunctors.

[ProbeNaturality](../../CatLib/CategoryTheory/Abelian/ProbeNaturality.lean) and [OnProbe](../../CatLib/TensorCategory/Module/ActionEnd/OnProbe.lean) compute U on the functor Hom(P,−) ⊗ X for projective P. The result is the internal Hom from the object representing Hom(P,−)* to X. [Nakayama](../../CatLib/TensorCategory/Module/ActionEnd/Nakayama.lean) uses a natural trivialization of the relative Serre functor to identify V(𝟙) as a Nakayama functor. It proves the linear duality Hom(X,V(𝟙)(P)) ≃ Hom(P,X)* with naturality in P and X.

[SymmetricForms](../../CatLib/TensorCategory/Module/ActionEnd/SymmetricForms.lean) proves the class function and filtered comparisons of Theorem 6.9. For any topologizing subcategory the end computes the forms vanishing on the kernel in Rex of the reflector quotient. [Ext](../../CatLib/TensorCategory/Module/ActionEnd/Ext.lean) proves Theorem 7.3 and the Ext comparison for U and V. Together these give both formulas of Corollary 7.5 in every degree, using Definitions 7.1 and 7.2.

[TwistNaturality](../../CatLib/TensorCategory/Module/ActionEnd/TwistNaturality.lean) proves naturality of (5.3) in both inputs. A natural trivialization of S then identifies the double-dual action with the ordinary action. [TensorParameter](../../CatLib/TensorCategory/Module/ActionEnd/TensorParameter.lean) combines this with the projection formula from the relative modular object library to prove Theorems 6.9 and 7.4 for all tensor parameters. Both the Hom and Ext equivalences have naturality checks in each variable.

## The Loewy filtration and a correction to §6.2

[Section 6.2 of arXiv v2](https://arxiv.org/pdf/1801.02493v2#page=26) asserts that taking the radical of each object defines a right exact functor. [Jacobson](../../CatLib/TensorCategory/Module/ActionEnd/Jacobson.lean) proves that this would force semisimplicity. The radical kills simples, so right exactness would force it to kill successive extensions along every composition series. [RadicalCounterexample](../../CatLib/TensorCategory/Module/ActionEnd/RadicalCounterexample.lean) applies the obstruction to the category of representations of Sweedler’s Hopf algebra.

[Loewy](../../CatLib/TensorCategory/Module/ActionEnd/Loewy.lean) constructs the topologizing subcategory of objects killed by each iterated radical. The reflector onto this subcategory gives the capital quotient. Its pointwise kernel is the iterated radical. [SocleDuality](../../CatLib/TensorCategory/Module/ActionEnd/SocleDuality.lean) proves (6.6) and identifies the subcategories with the usual socle filtration. Stage n consists of objects of Loewy length at most n.

[LoewyFiltration](../../CatLib/TensorCategory/Module/ActionEnd/LoewyFiltration.lean) takes the kernel of the same quotient **in Rex** for the radical ideal. Evaluation at projectives preserves this kernel and recovers the pointwise radical power. This gives the increasing exhaustive filtration (6.3) and the isomorphisms of Theorem 6.9 with symmetric forms vanishing on each radical ideal, using the Nakayama identification above.

The Reynolds ideal comparison, the second-layer decomposition and the modular action in §7.3 remain separate tasks.

## Application to reconstruction

[ActionEnd.reconstruct](../../CatLib/TensorCategory/Module/ActionEnd/Reconstruction.lean) is a consequence of the formalization. Over an algebraically closed field the adjoint algebra, even after forgetting its half-braiding, determines a nonzero finite exact indecomposable module category up to module equivalence. The acting category and the two modules have a common hom universe.

1. [NaturalAction](../../CatLib/TensorCategory/Module/ActionEnd/NaturalAction.lean) and [Operations](../../CatLib/TensorCategory/Module/ActionEnd/Operations.lean) identify the adjunction counit with a natural algebra action. A generalized element acting by zero everywhere is zero.
2. [Annihilator](../../CatLib/TensorCategory/Module/ActionEnd/Annihilator.lean) compares two actions of the same algebra. If no simple in the first module has annihilator contained in that of a given simple in the second, multiply separating operations along a composition series of a separator. The product vanishes on the separator, hence everywhere in the first module, yet acts epimorphically on the chosen simple in the second.
3. [SimpleEvaluation](../../CatLib/TensorCategory/Module/ActionEnd/SimpleEvaluation.lean) applies the projective interpolation from the character proof. Distinct simples have incomparable annihilators, so matching in both directions gives equal kernels. The internal endomorphism algebras are the resulting quotients. A matched pair of simples generates both modules, which yields the equivalence.
