/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:30:58 +08:00
-/
module

public import CatLib.TensorCategory.Center.ComparisonTensor
public import CatLib.TensorCategory.Center.SectionMultiplication

/-! # Monoidal isomorphisms and their component comparisons -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M : PicardModule k C)
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ
local notation "R" => M.morita.dual.equiv.functor
local notation "I" => positiveInduction k C M.carrier
local notation "J" => centerAction C M.carrier k
local notation "DC" => DualModuleCategory C M.carrier k
local notation "V" => Center.forget (DC)
local notation "L" => (J) ⋙ V
local notation "B" => (O) ⋙ U ⋙ R
variable {F G : Center C ⥤ Center C} [F.Monoidal] [G.Monoidal]

variable (i : F ⋙ centerAction C M.carrier k ⋙ Center.forget (DualModuleCategory C M.carrier k) ≅
    G ⋙ CenterOpposite.functor C ⋙ Center.forget Cᴹᵒᵖ ⋙ M.morita.dual.equiv.functor)

def component (Z : Center C) (m : M.carrier) :
    (F.obj Z).1 ⊙ₗ m ≅ (G.obj Z).1 ⊙ₗ m where
  hom := ev M (i.hom.app Z) m
  inv := ev M (i.inv.app Z) m
  hom_inv_id := congrArg (fun f => ev M f m) (i.hom_inv_id_app Z)
  inv_hom_id := congrArg (fun f => ev M f m) (i.inv_hom_id_app Z)

omit [F.Monoidal] [G.Monoidal] in
theorem component_linear (Z : Center C) (X : C) (m : M.carrier) :
    (αₗ (F.obj Z).1 X m).hom ≫ (component M i Z (X ⊙ₗ m)).hom =
      through ((N).obj X) (F.obj Z) (G.obj Z) (component M i Z m).hom ≫
        (αₗ (G.obj Z).1 X m).hom :=
  (linear_iff _ _ _ _ _).mp ((i.hom.app Z).unmop.hom.comm X m)

theorem component_tensor_iff (Z W : Center C) (m : M.carrier) :
    ev M (μ (F ⋙ L) Z W ≫ i.hom.app (Z ⊗ W)) m =
      ev M ((i.hom.app Z ⊗ₘ i.hom.app W) ≫ μ (G ⋙ B) Z W) m ↔
    (μ F Z W).f ⊵ₗ m ≫ (component M i (Z ⊗ W) m).hom =
      combine (F.obj Z) (F.obj W) (G.obj Z) (G.obj W)
        (component M i Z m).hom (component M i W m).hom ≫ (μ G Z W).f ⊵ₗ m := by
  rw [tensorHom_def']
  change (ev M (μ (L) (F.obj Z) (F.obj W)) m ≫ (μ F Z W).f ⊵ₗ m) ≫
    (component M i (Z ⊗ W) m).hom =
    ((F.obj Z).1 ⊴ₗ (component M i W m).hom ≫
      (component M i Z ((G.obj W).1 ⊙ₗ m)).hom) ≫ ev M (μ (B) (G.obj Z) (G.obj W)) m ≫
        (μ G Z W).f ⊵ₗ m ↔ _
  have r := tensor_step (F.obj Z) (F.obj W) (G.obj Z) (G.obj W) _ (component M i W m).hom _
    (component_linear M i Z (G.obj W).1 m)
  rw [ev_left,ev_right,Category.assoc,← Category.assoc _ _ ((μ G Z W).f ⊵ₗ m),
    Category.assoc ((F.obj Z).1 ⊴ₗ _),r,Category.assoc,cancel_epi]


def ofIso (h : NatTrans.IsMonoidal i.hom) : Comparison M.carrier F G where
  iso := component M i
  natural Z _ _ f := (i.hom.app Z).unmop.hom.hom.naturality f
  central f m := congrArg (fun u => ev M u m) (i.hom.naturality f)
  linear := component_linear M i
  tensor Z W m := (component_tensor_iff M i Z W m).mp
    (congrArg (fun u => ev M u m) (h.tensor Z W))

theorem comparison_iff :
    MonoidallyIsomorphic (F ⋙ L) (G ⋙ B) ↔ Nonempty (Comparison M.carrier F G) := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨ofIso M j h⟩
  rintro ⟨a⟩
  let z (Z : Center C) : (L).obj (F.obj Z) ≅ (B).obj (G.obj Z) := by
    let A := ((L).obj (F.obj Z)).unmop.obj
    let D := ((B).obj (G.obj Z)).unmop.obj
    let e : A.toFunctor ≅ D.toFunctor :=
      NatIso.ofComponents (a.iso Z) (fun f => a.natural Z f)
    have u : IsModuleNatTrans C e.hom := fun X m =>
      (linear_iff (F.obj Z) (G.obj Z) X _ _).mpr (a.linear Z X m)
    exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := A) (G := D) e u
      (IsModuleNatTrans.inv (C := C) e u))).mop
  let j : F ⋙ (L) ≅ G ⋙ (B) := NatIso.ofComponents z (by
    intro Z W f
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact a.central f m)
  refine ⟨j,isMonoidal_of_tensor j.hom ?_⟩
  intro Z W
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (component_tensor_iff M j Z W m).mpr (a.tensor Z W m)

end CatLib.SectionTransport
