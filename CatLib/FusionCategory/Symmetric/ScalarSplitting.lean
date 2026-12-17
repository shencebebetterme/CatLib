/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:54:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ContractionAlgebra
public import CatLib.CategoryTheory.Monoidal.SymmetricSummand
public import CatLib.TensorCategory.Module.RegularModuleHom
public import CatLib.FusionCategory.Symmetric.Condensation
public import CatLib.TensorCategory.Condensation.ExtensionEquivalence

/-! # A unit summand after extension of scalars (EGNO 9.10.8)

Work in the symmetric category of modules over the initial algebra.
An internal commutative algebra is thus an extension of the initial
algebra. The maps realizing the summand are adjoint to the generators.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits RightModules
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    {X B : C} [MonObj B]

include k in
/-- The generator and covector split the regular module off the free module. -/
theorem retract_of_contraction [HasRightDual X] (v : X ⟶ B) (w : (Xᘁ : C) ⟶ B)
    (h : (η_ X (Xᘁ)) ≫ (v ⊗ₘ w) ≫ μ[B] = η[B]) :
    Nonempty (Retract (regular B) ((rightModuleMonad B).free.obj X)) := by
  let P := (rightModuleMonad B).free.obj X
  let x : 𝟙_ C ⟶ P.A := η_ X (Xᘁ) ≫ X ◁ w
  let i := (regularHomLinearEquiv k B P).symm x
  let r : P ⟶ regular B := ((rightModuleMonad B).adj.homEquiv X (regular B)).symm v
  have ri : η[B] ≫ i.f = x := by
    rw [← regularHomLinearEquiv_apply k]
    exact LinearEquiv.apply_symm_apply _ _
  refine ⟨⟨i,r,?_⟩⟩
  apply (regularHomLinearEquiv k B _).injective
  rw [regularHomLinearEquiv_apply, regularHomLinearEquiv_apply]
  change η[B] ≫ i.f ≫ r.f = η[B] ≫ 𝟙 B
  rw [← Category.assoc, ri, Category.comp_id]
  unfold r
  rw [Monad.adj, Adjunction.mkOfHomEquiv_homEquiv]
  change (η_ X (Xᘁ) ≫ X ◁ w) ≫ v ▷ B ≫ μ[B] = _
  rw [Category.assoc, ← Category.assoc (X ◁ w), ← tensorHom_def', h]

variable [SymmetricCategory C] [CharZero k] [MonoidalClosed C]

include k in
theorem symmetrizer_ne_zero_of_regular_retract [IsCommMonObj B] (nz : ¬ IsZero B)
    (r : Retract (regular B) ((rightModuleMonad B).free.obj X)) :
    ∀ n, symmetrizer k X n ≠ 0 := by
  let (M N : RightModules B) :
      Epi (Functor.LaxMonoidal.μ (rightModuleMonad B).forget M N) := by
    rw [forget_tensorator]
    infer_instance
  let : MonoidalPreadditive (RightModules B) :=
    monoidalPreadditiveOfEpiTensorators (rightModuleMonad B).forget
  let F := LocalModules.symmetricFree B
  let : F.Additive := ⟨by
    intro V W f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ B = f ▷ B + g ▷ B
    simp⟩
  let p := (Retract.ofIso (freeUnitIsoRegular B)).trans r
  let q : Retract (F.obj (𝟙_ C)) (F.obj X) :=
    ⟨ObjectProperty.homMk p.i, ObjectProperty.homMk p.r, ObjectProperty.hom_ext _ p.retract⟩
  have nonzero : ¬ IsZero (𝟙_ (LocalModules B)) := by
    intro h
    exact nz ((LocalModules.forget B).map_isZero h)
  exact AlternatingPower.symmetrizer_ne_zero_after_split k F X nonzero
    ((Retract.ofIso (Functor.Monoidal.εIso F)).trans q)

variable [HasProducts.{0} C] [HasCoproducts.{0} C] [HasColimitsOfShape ℕ C]
    [IsFinitelyPresentable.{0} (𝟙_ C)]

/-- EGNO 9.10.8 for a dualizable object. The ambient category need only be
closed with the countable limits and colimits used in the construction
and a finitely presentable unit. No rigidity of other objects is assumed. -/
theorem symmetrizer_ne_zero_iff_split (X : C) [HasRightDual X] :
    (∀ n, symmetrizer k X n ≠ 0) ↔
      ∃ (B : C) (_ : MonObj B) (_ : IsCommMonObj B),
        ¬ IsZero B ∧ Nonempty (Retract (regular B) ((rightModuleMonad B).free.obj X)) := by
  constructor
  · intro h
    obtain ⟨B,m,c,v,w,nz,e⟩ := exists_contraction_algebra k X h
    exact ⟨B,m,c,nz,retract_of_contraction k v w e⟩
  · rintro ⟨B,m,c,nz,⟨r⟩⟩
    exact symmetrizer_ne_zero_of_regular_retract k nz r

end CatLib

namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (A : C) [MonObj A] [IsCommMonObj A]
    [Abelian (LocalModules A)] [MonoidalPreadditive (LocalModules A)]
    [Linear k (LocalModules A)] [MonoidalLinear k (LocalModules A)]
    [MonoidalClosed (LocalModules A)]
    [HasProducts.{0} (LocalModules A)] [HasCoproducts.{0} (LocalModules A)]
    [HasColimitsOfShape ℕ (LocalModules A)]
    [IsFinitelyPresentable.{0} (𝟙_ (LocalModules A))]

/-- For a commutative base algebra, the extension corresponding to an
internal commutative algebra `B` is `extensionMap A B : A ⟶ B`. The
relative tensor product with `B` is the underlying object of the free
module in the conclusion. -/
theorem symmetrizer_ne_zero_iff_extension (X : LocalModules A) [HasRightDual X] :
    (∀ n, symmetrizer k X n ≠ 0) ↔
      ∃ B : CommMon (LocalModules A), ¬ IsZero B.X ∧
        Nonempty (Retract (regular B.X) ((rightModuleMonad B.X).free.obj X)) := by
  rw [symmetrizer_ne_zero_iff_split]
  constructor
  · rintro ⟨B, m, c, h, r⟩
    exact ⟨CommMon.mk B, h, r⟩
  · rintro ⟨B, h, r⟩
    exact ⟨B.X, inferInstance, inferInstance, h, r⟩

end CatLib.LocalModules
