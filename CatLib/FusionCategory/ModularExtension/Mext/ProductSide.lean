/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Centralizers of the two factors in a Deligne product, and the transparent fermion of a
super-modular category.
-/
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.Modular.Vafa
public import CatLib.TensorCategory.AssociatorTwist
public import CatLib.TensorCategory.NilpotentSubcategory
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
open CatLib
/-! # Centralizing the two factors of a Deligne product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v v₁ v₂ u u₁ u₂ u₃

namespace CatLib.TensorCategory

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [AdmitsFusion ℂ B] [DaggerCategory B] [DaggerLinear B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- A super-modular category has a transparent fermion `ψ`: a transparent object whose
braiding with itself is `-𝟙` and whose tensor square is the unit object; and every transparent
simple object is isomorphic to the unit object or to `ψ`. -/
theorem IsSuperModular.exists_simple_fermion (h : IsSuperModular B θ) :
    ∃ ψ : B, mugerCenter B ψ ∧ (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) ∧ Nonempty (ψ ⊗ ψ ≅ 𝟙_ B) ∧
      ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := B)
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h.2.2
  let X' : (mugerCenter B).FullSubcategory := F.objPreimage SVec.fermion
  let e : F.obj X' ≅ SVec.fermion := F.objObjPreimageIso SVec.fermion
  have h1 : (β_ (F.obj X') (F.obj X')).hom = -𝟙 _ :=
    braiding_self_eq_neg_id_of_iso e SVec.braiding_fermion_fermion
  have h2 : (β_ X' X').hom = -𝟙 _ := braiding_self_eq_neg_id_of_map (k := ℂ) F h1
  refine ⟨X'.obj, X'.property, ?_, ?_, ?_⟩
  · have h3 := congrArg (mugerCenter B).ι.map h2
    rw [Functor.map_neg, CategoryTheory.Functor.map_id] at h3
    exact h3
  · obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
    let i : F.obj (X' ⊗ X') ≅ F.obj (𝟙_ _) :=
      (Functor.Monoidal.μIso F X' X').symm ≪≫ (e ⊗ᵢ e) ≪≫ t ≪≫ Functor.Monoidal.εIso F
    exact ⟨(mugerCenter B).ι.mapIso (F.preimageIso i)⟩
  · intro c hc hcm
    let Y : (mugerCenter B).FullSubcategory := ⟨c, hcm⟩
    have hY : Simple Y :=
      (SemisimpleAbelian.simple_fullSubcategory_iff ℂ (mugerCenter B) Y).2 hc
    have hFY : Simple (F.obj Y) := simple_obj F Y
    rcases SVec.nonempty_iso_unit_or_fermion_of_simple (F.obj Y) with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inl ⟨(mugerCenter B).ι.mapIso (F.preimageIso (φ ≪≫ Functor.Monoidal.εIso F))⟩
    · exact Or.inr ⟨(mugerCenter B).ι.mapIso (F.preimageIso (φ ≪≫ e.symm))⟩

end SuperModular

end CatLib.TensorCategory
