/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:08:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitComposition
public import CatLib.TensorCategory.Module.MoritaSecondDual
public import CatLib.TensorCategory.Module.MoritaEquivalence
public import CatLib.TensorCategory.Module.RestrictAction

/-! # Recovering a module category from the Hom comparison (EGNO 7.12.16)

An object `n` gives the functor sending `H : M → C` to `m ↦ H(m) ⊙ n`.
Under restriction by the second Morita dual comparison this is a
module functor in `n`, with lineator the action associator. The regular
module equivalence and the local equivalence of (7.36) prove it is an
equivalence when `M` is faithful and exact.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian
universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "R" => RightExactModuleFunctor C M N k
local notation "W" => RightExactModuleFunctor D Q R k
local notation "L" => moritaSecondDual k C M

/-- Send an object `n` to postcomposition with its orbit functor. -/
def moritaYoneda : N ⥤ W :=
  orbitComparison k C N ⋙ moritaHom k M (regularExactModuleAction C) exactN

local notation "J" => moritaYoneda k M exactN

theorem moritaYoneda_obj (n : N) (H : Q) (m : M) :
    (((J).obj n).obj.toFunctor.obj H).obj.toFunctor.obj m = H.obj.toFunctor.obj m ⊙ₗ n := rfl

include exactM in
/-- The comparison functor is an equivalence on underlying categories. -/
theorem moritaYoneda_isEquivalence
    (faithful : IsFaithfulModuleCategory C M) : (J).IsEquivalence := by
  let := moritaHom_isEquivalence k M exactM (regularExactModuleAction C) exactN faithful
  unfold moritaYoneda
  infer_instance

/-- The lineator combines the comparison for composition with the
associativity isomorphism of the original action. -/
def moritaYonedaLineator (X : C) (n : N) :
    letI := RestrictAction.action (L) W
    X ⊙ₗ (J).obj n ≅ (J).obj (X ⊙ₗ n) := by
  letI := RestrictAction.action (L) W
  exact moritaHomCompIso k M (regularExactModuleAction C) (regularExactModuleAction C) exactN
      ((ModuleFunctor.regularExactAction k C).obj X) ((orbitComparison k C N).obj n) ≪≫
    (moritaHom k M (regularExactModuleAction C) exactN).mapIso (orbitComposition k X n)

theorem moritaYonedaLineator_app (X : C) (n : N) (H : Q) (m : M) :
    (((moritaYonedaLineator k M exactN X n).hom.hom.hom.app H).hom.hom.app m) =
      (αₗ (H.obj.toFunctor.obj m) X n).hom := by
  change 𝟙 _ ≫ (αₗ (H.obj.toFunctor.obj m) X n).hom = _
  rw [Category.id_comp]

set_option maxHeartbeats 1000000 in
/-- The functor is linear for the original action on `N` and the
restricted precomposition action on the target. -/
@[instance_reducible] def moritaYoneda_linear :
    letI := RestrictAction.action (L) W
    (J).LeftLinear C := by
  letI := RestrictAction.action (L) W
  letI : (J).LaxLeftLinear C := {
    μₗ X n := (moritaYonedaLineator k M exactN X n).hom
    μₗ_naturality_left := by
      intro X Y f n
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext H
      apply ModuleFunctor.Hom.ext
      ext m
      let A := H.obj.toFunctor.obj m
      change (A ◁ f) ⊵ₗ n ≫ 𝟙 _ ≫ (αₗ A Y n).hom =
        (𝟙 _ ≫ (αₗ A X n).hom) ≫ A ⊴ₗ f ⊵ₗ n
      simp
    μₗ_naturality_right := by
      intro X n n' f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext H
      apply ModuleFunctor.Hom.ext
      ext m
      let A := H.obj.toFunctor.obj m
      change (A ⊗ X) ⊴ₗ f ≫ 𝟙 _ ≫ (αₗ A X n').hom =
        (𝟙 _ ≫ (αₗ A X n).hom) ≫ A ⊴ₗ X ⊴ₗ f
      simp
    μₗ_associativity := by
      intro X Y n
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext H
      apply ModuleFunctor.Hom.ext
      ext m
      let A := H.obj.toFunctor.obj m
      change (𝟙 _ ≫ (αₗ A (X ⊗ Y) n).hom) ≫ A ⊴ₗ (αₗ X Y n).hom =
        ((((δ (L) X Y).unmop.unmop.hom.hom.app H).hom.hom.app m) ⊵ₗ n ≫ 𝟙 _) ≫
          (𝟙 _ ≫ (αₗ (A ⊗ X) Y n).hom) ≫ (𝟙 _ ≫ (αₗ A X (Y ⊙ₗ n)).hom)
      simp only [moritaSecondDual_δ_app, Category.comp_id, Category.id_comp]
      rw [← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id,
        id_actionHomLeft, Category.id_comp]
    μₗ_unitality := by
      intro n
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext H
      apply ModuleFunctor.Hom.ext
      ext m
      let A := H.obj.toFunctor.obj m
      change (((η (L)).unmop.unmop.hom.hom.app H).hom.hom.app m) ⊵ₗ n ≫ 𝟙 _ =
        (𝟙 _ ≫ (αₗ A (𝟙_ C) n).hom) ≫ A ⊴ₗ (λₗ[C] n).hom
      simp only [moritaSecondDual_η_app, Category.comp_id, Category.id_comp]
      exact rightUnitor_actionHom A n }
  letI (X : C) (n : N) : IsIso (μₗ (J) X n) := (moritaYonedaLineator k M exactN X n).isIso_hom
  exact ModuleInternalHom.leftLinearOfIsIso (J)

/-- The recovered category is equivalent to the original one as a
module category over the original acting category. -/
def moritaYonedaEquivalence
    (faithful : IsFaithfulModuleCategory C M) :
    letI := RestrictAction.action (L) W
    ModuleEquivalence C N W := by
  letI := RestrictAction.action (L) W
  exact { toFunctor := J
          linear := moritaYoneda_linear k M exactN
          isEquivalence := moritaYoneda_isEquivalence k M exactM exactN faithful }

end CatLib.DualModuleCategory
