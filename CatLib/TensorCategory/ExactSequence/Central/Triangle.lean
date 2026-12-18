/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:52:38 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Strong

/-! # Identification with the free functor as tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

section
variable {G : C ⥤ D} [G.LaxMonoidal] [R.LaxMonoidal] [a.IsMonoidal]

theorem monoidal_of_transpose (t : F ⟶ G)
    (h : NatTrans.IsMonoidal (a.unit ≫ Functor.whiskerRight t R)) : t.IsMonoidal := by
  let u := a.unit ≫ Functor.whiskerRight t R
  let z := F.leftUnitor.inv ≫ Functor.whiskerRight u F ≫ (Functor.associator G R F).hom ≫
    Functor.whiskerLeft G a.counit ≫ G.rightUnitor.hom
  have eq : t = z := by
    ext X
    change t.app X = 𝟙 _ ≫ F.map (a.unit.app X ≫ R.map (t.app X)) ≫ 𝟙 _ ≫
      a.counit.app (G.obj X) ≫ 𝟙 _
    rw [id_comp,comp_id,id_comp,F.map_comp,assoc]
    erw [a.counit.naturality,a.left_triangle_components_assoc]
    rfl
  rw [eq]
  unfold z u
  infer_instance

end

namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
variable [RigidCategory C]
local notation "H" => unitInternalHom a
open scoped CentralMonObj
local notation "K" => modules a

local notation "T" => rightModuleMonad (A)
local notation "U" => Monad.forget (T)
local notation "J" => Monad.free (T)

theorem freeIso_natural {X Y : C} (f : X ⟶ Y) :
    (J).map f ≫ (freeIso a Y).hom = (freeIso a X).hom ≫ (K).map (F.map f) := by
  apply ((T).adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right]
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  have un (Z : C) : (T).adj.unit.app Z = (T).η.app Z := comp_id _
  rw [un,un]
  change f ≫ (T).η.app Y ≫ (freeIso a Y).hom.f =
    ((T).η.app X ≫ (freeIso a X).hom.f) ≫ R.map (F.map f)
  rw [freeIso_unit,freeIso_unit]
  exact a.unit.naturality f

def triangle : (J) ≅ F ⋙ (K) :=
  NatIso.ofComponents (freeIso a) (freeIso_natural a)

open Limits
variable [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

theorem triangle_monoidal : letI := lax a
    NatTrans.IsMonoidal (triangle a).hom := by
  let := lax a
  let : (T).adj.IsMonoidal := by
    let := (T).adj.leftAdjointOplaxMonoidal
    infer_instance
  apply monoidal_of_transpose (T).adj
  let : R.LaxMonoidal := inferInstanceAs ((K) ⋙ (U)).LaxMonoidal
  let : a.IsMonoidal := by
    constructor
    · apply (a.homEquiv _ _).symm.injective
      change F.map ((MonObj.one (X := A) ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) ≫ e =
        (a.homEquiv _ _).symm ((a.homEquiv _ _) (η F))
      rw [comp_id,id_comp,comp_id,Equiv.symm_apply_apply,one_counit]
    · intro X Y
      change μ (U) ((K).obj X) ((K).obj Y) ≫ (tensorator a X Y).f = _
      rw [CentralMonObj.forget_tensorator]
      exact quotient_tensorator a X Y
  have eq : (T).adj.unit ≫ Functor.whiskerRight (triangle a).hom (U) =
      a.unit ≫ (Functor.associator F (K) (U)).inv := by
    ext X
    change (T).adj.unit.app X ≫ (freeIso a X).hom.f = a.unit.app X ≫ 𝟙 _
    have un : (T).adj.unit.app X = (T).η.app X := comp_id _
    rw [un,freeIso_unit,comp_id]
  rw [eq]
  infer_instance

end TensorFunctor
end CatLib
