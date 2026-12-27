/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:10:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.DeligneTensorator

/-! # Strong monoidal functors descended along a Deligne exterior product

The exterior tensorator extends uniquely in its two variables. The pentagon
and the two unit laws are diagrams of separately right exact functors, so
their restrictions to exterior objects suffice. The coherence calculations
use the same bifunctor diagrams as Mathlib's monoidal localization theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib.ExteriorTensorator
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {X P A : Type*} [Category* X] [Category* P] [Category* A]
    [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory A]
    (U : X ⥤ P) [U.Monoidal] (F : P ⥤ A) (G : X ⥤ A) [G.Monoidal] (e : U ⋙ F ≅ G)

variable (j : curriedTensorPre F ≅ curriedTensorPost F)
    (hj : ∀ x y, (j.hom.app (U.obj x)).app (U.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ U x y))

include hj

open CategoryTheory.Functor.LaxMonoidal.ofBifunctor

set_option backward.defeqAttrib.useBackward true in
theorem associativity (x y z : X) :
    (((firstMap j.hom).app (U.obj x)).app (U.obj y)).app (U.obj z) =
      (((secondMap j.hom).app (U.obj x)).app (U.obj y)).app (U.obj z) := by
  dsimp
  rw [hj, hj,
    app_iso U F G e j hj (μIso U _ _) (Iso.refl _),
    app_iso U F G e j hj (Iso.refl _) (μIso U _ _)]
  monoidal_simps
  simp only [comp_obj, μIso_hom, Iso.refl_hom, Category.id_comp, μIso_inv, Iso.refl_inv,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Functor.map_comp, Category.assoc,
    ← comp_whiskerRight_assoc, δ_μ_map_assoc, Iso.inv_hom_id_app, id_whiskerRight,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_tensor]
  simp [← whisker_exchange_assoc, tensor_whiskerLeft_symm, -tensor_whiskerLeft,
    ← Functor.LaxMonoidal.associativity_assoc G, ← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
theorem leftUnit (x : X) :
    (leftMapₗ F).app (U.obj x) =
      (topMapₗ (εIso G ≪≫ e.symm.app _ ≪≫ F.mapIso (εIso U).symm).hom ≫
        j.hom.app (𝟙_ P) ≫ bottomMapₗ F).app (U.obj x) := by
  have h := NatTrans.congr_app ((j).hom.naturality (εIso U).inv) (U.obj x)
  dsimp at h ⊢
  monoidal_simps
  simp [reassoc_of% h, hj, ← comp_whiskerRight_assoc,
    -comp_whiskerRight, tensorHom_def, ← whisker_exchange_assoc, ← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
theorem rightUnit (x : X) :
    (leftMapᵣ F).app (U.obj x) =
      (topMapᵣ (εIso G ≪≫ e.symm.app _ ≪≫ F.mapIso (εIso U).symm).hom ≫
        ((flipFunctor _ _ _).map j.hom).app (𝟙_ P) ≫ bottomMapᵣ F).app (U.obj x) := by
  have h := ((j).hom.app (U.obj x)).naturality (εIso U).inv
  dsimp at h ⊢
  monoidal_simps
  simp [reassoc_of% h, hj, tensorHom_def,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.map_comp]
end CatLib.ExteriorTensorator

namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    [MonoidalCategory (C × D)] [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)
variable [T.tensor.obj.Monoidal] (F : P ⥤ A) [F.Linear k] [PreservesFiniteColimits F]
    (G : C × D ⥤ A) [G.Monoidal] (e : T.tensor.obj ⋙ F ≅ G)
local notation "rex" => rightExactLinear k P A

section
variable [∀ X : P, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : P, PreservesFiniteColimits (tensorRight X)]
    [∀ X : A, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : A, PreservesFiniteColimits (tensorRight X)]
variable {X : Type*} [Category* X] [MonoidalCategory X]
    (U : X ⥤ P) [U.Monoidal] (H : X ⥤ A) [H.Monoidal] (i : U ⋙ F ≅ H)
    (test : DetectsTransformations k A U.obj)
    (j : curriedTensorPre F ≅ curriedTensorPost F)
    (hj : ∀ x y, (j.hom.app (U.obj x)).app (U.obj y) =
      (i.hom.app x ⊗ₘ i.hom.app y) ≫ μ H x y ≫ i.inv.app (x ⊗ y) ≫ F.map (δ U x y))

set_option backward.defeqAttrib.useBackward true in
/-- Given a tensorator extending the prescribed one on a detecting family,
all three coherence laws follow by testing on that family. -/
def coreMonoidalOfTensorator : F.CoreMonoidal := by
  refine Functor.CoreMonoidal.ofBifunctor
    (εIso H ≪≫ i.symm.app _ ≪≫ F.mapIso (εIso U).symm) j ?_ ?_ ?_
  · apply hom₃_ext_of_detects test
    · intro x
      constructor
      · intro y
        change rex (F ⋙ tensorLeft (F.obj x ⊗ F.obj y))
        exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
      · intro z
        change rex ((F ⋙ tensorLeft (F.obj x)) ⋙ tensorRight (F.obj z))
        exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    · intro x
      constructor
      · intro y
        change rex ((tensorLeft y ⋙ tensorLeft x) ⋙ F)
        exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
      · intro z
        change rex ((tensorRight z ⋙ tensorLeft x) ⋙ F)
        exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    · intro y z
      change rex ((F ⋙ tensorRight (F.obj y)) ⋙ tensorRight (F.obj z))
      exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    · intro y z
      change rex (tensorRight (y ⊗ z) ⋙ F)
      exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    · exact ExteriorTensorator.associativity U F H i _ hj
  · apply test
    · change rex (F ⋙ tensorLeft (𝟙_ A))
      exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    · exact ⟨inferInstanceAs (PreservesFiniteColimits F),inferInstance⟩
    · exact ExteriorTensorator.leftUnit U F H i _ hj
  · apply test
    · change rex (F ⋙ tensorRight (𝟙_ A))
      exact ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    · exact ⟨inferInstanceAs (PreservesFiniteColimits F),inferInstance⟩
    · exact ExteriorTensorator.rightUnit U F H i _ hj

end

variable [RigidCategory P] [RigidCategory A]

/-- A right exact linear functor inherits a strong monoidal structure from
a monoidal functor on exterior products and an isomorphism of restrictions. -/
def coreMonoidalOfExterior : F.CoreMonoidal :=
  coreMonoidalOfTensorator (k := k) F T.tensor.obj G e T.hom_ext
    (T.tensoratorOfExterior F G e) (T.tensoratorOfExterior_app F G e)

@[instance_reducible]
def monoidalOfExterior : F.Monoidal := (T.coreMonoidalOfExterior F G e).toMonoidal

@[reassoc] theorem monoidalOfExterior_ε :
    letI := T.monoidalOfExterior F G e
    ε F = ε G ≫ e.inv.app _ ≫ F.map (η T.tensor.obj) := rfl

@[reassoc] theorem monoidalOfExterior_μ (x y : C × D) :
    letI := T.monoidalOfExterior F G e
    μ F (T.tensor.obj.obj x) (T.tensor.obj.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ T.tensor.obj x y) :=
  T.tensoratorOfExterior_app F G e x y

/-- The original comparison on exterior products is monoidal. -/
theorem monoidalOfExterior_isMonoidal :
    letI := T.monoidalOfExterior F G e
    e.hom.IsMonoidal := by
  let := T.monoidalOfExterior F G e
  refine ⟨?_, fun x y => ?_⟩
  · simp [monoidalOfExterior_ε]
  · simp [monoidalOfExterior_μ]

end CatLib.DeligneTensorProduct
