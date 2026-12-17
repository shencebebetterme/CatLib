/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:12:49 +08:00
-/
import papers.P20200614_Davydov_Nikshych_BraidedPicardGroups.Main
import papers.P20230706_Decoppet_Xu_LocalModules.Main

/-! # Applications of the higher condensation reader -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory

namespace HigherCondensationTests
open TwoVect BraidedModCat
open MonoidalCategory
universe u v w

variable (K : Type w) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Type u) [Category.{v} C] [BraidedFusionCategory K C]

/-- A singular categorical S-matrix obstructs any underlying biequivalence. -/
theorem singular_obstruction (r : RibbonStructure C) (h : ¬ r.IsModular K) :
    ¬ Nonempty (Biequivalence (BraidedModCat.{v,u} K C) (TwoVect.{w,w+1} K)) :=
  fun ⟨e⟩ => h (modular_of_biequivalence K r e)

/-- Every modular ribbon choice gives the same simple-loop count. -/
theorem modular_loops (r : RibbonStructure C) (h : r.IsModular K) :
    Subsingleton (SimpleClass (regular K C ⟶ regular K C)) :=
  (rankOne_iff K C).mpr (r.isMugerNondegenerate_of_isModular K h)

example (X : C) (h : ∀ Y : C, Centralizes X Y) (Y : C) :
    (((regularLoops K C).functor.obj ⟨X,fun Z _ => h Z⟩).obj.obj.toFunctor.obj Y) = Y ⊗ X := rfl

example (M : BraidedModCat.{v,u} K C) (F : regular K C ⟶ M) (X : C) :
    M.σ X (F.obj.obj.toFunctor.obj (𝟙_ C)) = 𝟙 _ := M.transparent_eval F X

example (M : BraidedModCat.{v,u} K C) (m : M.transparent.FullSubcategory) :
    (M.regularHom.functor.obj (M.orbit m)) ≅ m :=
  M.regularHom.counitIso.app m

example (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    ¬ Nonempty (Biequivalence (BraidedModCat.{u,u+1} K (SVec K)) (TwoVect.{u,u+1} K)) :=
  super_no_biequivalence K

/-- In the modular case the remaining object test is precisely the
existence of a transparent nonzero object in every simple module. -/
theorem modular_twoVect_iff {L : Type u} [Field L] [IsAlgClosed L] [CharZero L]
    {D : Type (u+1)} [Category.{u} D] [BraidedFusionCategory L D]
    (r : RibbonStructure D) (h : r.IsModular L) :
    Nonempty (Biequivalence (BraidedModCat.{u,u+1} L D) (TwoVect.{u,u+1} L)) ↔
      ∀ M : BraidedModCat.{u,u+1} L D, SimpleObject M →
        ∃ m : M.base, M.transparent m ∧ ¬ Limits.IsZero m := by
  rw [BraidedModCat.biequivalence_iff]
  exact and_iff_right (r.isMugerNondegenerate_of_isModular L h)

end HigherCondensationTests

#print axioms HigherCondensationTests.modular_twoVect_iff

#print axioms HigherCondensationTests.singular_obstruction
#print axioms HigherCondensationTests.modular_loops
#print axioms TwoVect.rightPresentation
#print axioms TwoVect.ActionIso.induced_left
#print axioms TwoVect.ActionIso.laws_iff
#print axioms TwoVect.actionBraidingEquiv
#print axioms TwoVect.BraidedModCat.bicategory
#print axioms TwoVect.BraidedModCat.forgetFullyFaithful
#print axioms TwoVect.BraidedModCat.regularBraiding
#print axioms TwoVect.BraidedModCat.regular_σ
#print axioms TwoVect.ActionIso.laws_of_jointly_faithful
#print axioms TwoVect.ActionIso.pullback_laws
#print axioms TwoVect.BraidedModCat.liftEquivalence
#print axioms TwoVect.BraidedModCat.orbitEquiv
#print axioms TwoVect.BraidedModCat.orbitEquiv_eq
#print axioms TwoVect.BraidedModCat.regularHom
#print axioms TwoVect.BraidedModCat.regularLoops
#print axioms TwoVect.BraidedModCat.simpleLoops
#print axioms TwoVect.BraidedModCat.symmetricLabels
#print axioms Gray.Algebra.regularRight
#print axioms Gray.Algebra.unitBraided
#print axioms Gray.Algebra.regularBimodule
#print axioms Gray.Algebra.Bimodule.Map.left
#print axioms Gray.Algebra.Bimodule.forget
#print axioms Gray.Algebra.Outer.square
#print axioms Gray.Algebra.Outer.multiplication
#print axioms Gray.Algebra.Separable.splitEpi
#print axioms Gray.Algebra.Separable.toCondensation
#print axioms Gray.Algebra.LocalModule.liftSeparable
#print axioms Gray.Algebra.Etale.condense
#print axioms Gray.Algebra.Etale.sylleptic
#print axioms Gray.Algebra.Etale.ofThin
#print axioms Gray.Algebra.UnitAction.localModule
#print axioms Gray.Algebra.RightModule.Map.comp
#print axioms Gray.Algebra.RightModule.Holonomy.compatible_id_iff
#print axioms Gray.Algebra.RightModule.Holonomy.compatible_comp
#print axioms Gray.Algebra.Module.bicategory
#print axioms Gray.Algebra.Module.strict
#print axioms Gray.Algebra.Module.compatible_adjunction
#print axioms Gray.Algebra.LocalModule.bicategory
#print axioms Gray.Algebra.LocalModule.strict
#print axioms Gray.Algebra.LocalModule.forgetFullyFaithful
#print axioms Gray.Algebra.LocalModule.liftLeft
#print axioms Gray.Algebra.LocalModule.liftRight
#print axioms Gray.Algebra.LocalModule.equivalenceEquiv
#print axioms Gray.Algebra.LocalModule.isEquivalence_iff
#print axioms Gray.Algebra.LocalModule.simpleEquiv
#print axioms Gray.Algebra.LocalModule.locallyFiniteSemisimple
#print axioms Gray.Algebra.LocalModule.simpleObject_iff
#print axioms Gray.Algebra.LocalModule.localEnd
#print axioms Gray.Algebra.LocalModule.localEndFusion
#print axioms TwoVect.InternalModule.holonomyEquiv
#print axioms TwoVect.LocalModule.globalPreserves_iff
#print axioms TwoVect.AlgebraObject.localBiequivalence
#print axioms TwoVect.AlgebraObject.regularLocal
#print axioms TwoVect.AlgebraObject.regularLocal_app
#print axioms TwoVect.LocalModule.locallyFiniteSemisimple
#print axioms TwoVect.LocalModule.hasAdjoints
#print axioms TwoVect.LocalModule.simple_regular_iff
#print axioms TwoVect.LocalModule.regularFusion
#print axioms Local.equal_on_summands
#print axioms TwoVect.BraidedModCat.simpleEquiv
#print axioms TwoVect.BraidedModCat.preserves_mate
#print axioms TwoVect.BraidedModCat.leftAdjointData
#print axioms TwoVect.BraidedModCat.rightAdjointData
#print axioms TwoVect.ActionIso.descend_laws
#print axioms TwoVect.BraidedModCat.liftSplitting
#print axioms TwoVect.BraidedModCat.condensationComplete
#print axioms ModCat.directSum
#print axioms ModCat.hasSimpleDecompositions
#print axioms TwoVect.BraidedModCat.Product.jointlyFull
#print axioms TwoVect.BraidedModCat.liftDirectSum
#print axioms TwoVect.BraidedModCat.finiteSums
#print axioms TwoVect.BraidedModCat.simpleDecompositions
#print axioms TwoVect.BraidedModCat.finiteSemisimple_iff_cover
#print axioms TwoVect.BraidedModCat.finiteSemisimple_iff
#print axioms TwoVect.BraidedModCat.finiteSemisimple_of_splittings
#print axioms TwoVect.BraidedModCat.linked_iff
#print axioms TwoVect.BraidedModCat.connected_iff
#print axioms TwoVect.BraidedModCat.regular_generates
#print axioms TwoVect.BraidedModCat.reconstruction
#print axioms CondensationMonad.Splitting.changeTarget
#print axioms TwoVect.LocalModule.hasFiniteSums
#print axioms TwoVect.LocalModule.hasSimpleDecompositions
#print axioms TwoVect.LocalModule.finiteSimpleObjects_iff
#print axioms TwoVect.LocalModule.condensationComplete
#print axioms TwoVect.LocalModule.finiteSemisimple_iff
#print axioms TwoVect.BraidedModCat.regularSymmetric
#print axioms TwoVect.BraidedModCat.rankOne_iff
#print axioms TwoVect.BraidedModCat.loopsVec_iff
#print axioms TwoVect.LocalModule.regularLoops
#print axioms TwoVect.LocalModule.rankOne_iff
#print axioms TwoVect.LocalModule.nondegenerate_of_biequivalence
#print axioms Linked.equivalent_of_rank_one
#print axioms Connected.finiteSimpleObjects_of_rank_one
#print axioms connected_of_biequivalence_twoVect
#print axioms ModCat.forget_full
#print axioms ModCat.forget_isEquivalence
#print axioms TwoVect.Resize.pseudofunctor
#print axioms TwoVect.simpleClassPiEquiv
#print axioms TwoVect.card_simpleClass_fin
#print axioms Comparison.local_toTwoVect
#print axioms Comparison.twoVectOfGenerator
#print axioms Comparison.twoVectOfConnected
#print axioms TwoVect.BraidedModCat.biequivalence_iff
#print axioms TwoVect.LocalModule.trivialization
#print axioms TwoVect.LocalModule.biequivalence_iff
#print axioms TwoVect.LocalModule.regularToVec
#print axioms TwoVect.LocalModule.finiteSemisimple_of_connected
#print axioms TwoVect.BraidedModCat.modular_iff_loopsVec
#print axioms TwoVect.BraidedModCat.fibonacciLoops
#print axioms TwoVect.BraidedModCat.super_no_biequivalence
#print axioms Gray.Ordered.Alg.rightBiequivalence
#print axioms Gray.Ordered.Alg.interfacesWatts
#print axioms Gray.Ordered.Alg.Relative.universal
#print axioms Gray.Ordered.Alg.Relative.mappedIsColimit
#print axioms Gray.Ordered.Alg.multiplicationEquivalence
#print axioms Gray.Ordered.Alg.separable
#print axioms Gray.Ordered.Alg.Local.holonomyEquiv
#print axioms Gray.Ordered.Alg.Local.tensorUniversal
#print axioms Gray.Ordered.Alg.Local.underlying_cross
#print axioms Gray.Ordered.Alg.Local.induction_braided
#print axioms Gray.Ordered.Alg.Local.hasDuals
#print axioms Gray.Ordered.Alg.successiveBraided
#print axioms Gray.Ordered.Alg.successive_induction
#print axioms Gray.Ordered.Alg.Local.centerBraided
#print axioms Gray.Ordered.Alg.Local.morita_iff_eq
#print axioms Gray.Ordered.Alg.CondensedCenter.interfaces
#print axioms Gray.Ordered.Alg.CondensedCenter.braided
#print axioms Gray.Ordered.Alg.quotientBraided
#print axioms Gray.Ordered.Alg.dual_iff_coset
#print axioms Gray.Ordered.Alg.interfaceCosets
#print axioms Gray.Ordered.Alg.morita_iff_conjugate
#print axioms Gray.Ordered.Alg.Local.boundary_unique
#print axioms Gray.Ordered.Alg.whole_terminal
#print axioms Gray.Ordered.Alg.not_simple_identity
