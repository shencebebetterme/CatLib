/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:06:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualOrbit
public import CatLib.TensorCategory.Module.RegularDual

/-! # Composing the orbit functor with right tensoring

The regular-module equivalence can be realized by the explicit functor
`n ↦ (X ↦ X ⊙ n)`. Under this equivalence the given action on the module
category corresponds to precomposition with right tensoring.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C N : Type*}
  [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N] [LinearModuleCategory C N k]

variable (C N) in
/-- The inverse of the regular-module equivalence on right-exact functors,
with the action functors and their canonical lineators as its values. -/
def orbitComparison : N ⥤ RightExactModuleFunctor C C N k :=
  (rightExactModuleFunctor C C N k).lift (ModuleFunctor.regularAction C N) fun n =>
    (orbitModuleFunctor (C := C) k n).property

instance : (orbitComparison k C N).IsEquivalence := by
  let L := orbitComparison k C N
  let E := (regularEquivalence k C N).functor
  let i : L ⋙ E ≅ 𝟭 N := NatIso.ofComponents (fun n => λₗ[C] n) (by
    intro x y f
    exact (actionUnitIso_hom_naturality f).symm)
  let : (L ⋙ E).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right L E

variable [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The comparison at `A` is `(A ⊗ X) ⊙ n ≅ A ⊙ (X ⊙ n)`. -/
def orbitComposition (X : C) (n : N) :
    (postcompose C ((orbitComparison k C N).obj n)).obj
        ((ModuleFunctor.regularExactAction k C).obj X) ≅
      (orbitComparison k C N).obj (X ⊙ₗ n) := by
  let F := (postcompose C ((orbitComparison k C N).obj n)).obj
    ((ModuleFunctor.regularExactAction k C).obj X)
  let G := (orbitComparison k C N).obj (X ⊙ₗ n)
  let e : F.obj.toFunctor ≅ G.obj.toFunctor :=
    NatIso.ofComponents (fun A => αₗ A X n) (by
      intro A B f
      change (f ▷ X) ⊵ₗ n ≫ (αₗ B X n).hom = (αₗ A X n).hom ≫ f ⊵ₗ (X ⊙ₗ n)
      simp)
  have equiv : IsModuleNatTrans C e.hom := by
    intro A B
    change ((αₗ A (B ⊗ X) n).inv ≫ (α_ A B X).inv ⊵ₗ n) ≫
      (αₗ (A ⊗ B) X n).hom =
      A ⊴ₗ (αₗ B X n).hom ≫ (αₗ A B (X ⊙ₗ n)).inv
    apply (cancel_mono (αₗ A B (X ⊙ₗ n)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← associator_actionHom, ← comp_actionHomLeft_assoc, Iso.inv_hom_id,
      id_actionHomLeft, Category.id_comp, Iso.inv_hom_id_assoc]
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk e equiv (equiv.inv e))

theorem orbitComposition_app (X : C) (n : N) (A : C) :
    (orbitComposition k X n).hom.hom.hom.app A = (αₗ A X n).hom := rfl

end CatLib.DualModuleCategory
