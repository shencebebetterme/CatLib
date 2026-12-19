/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:06:13 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.CentralEquivalence
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Balanced

/-! # Computing the two strengths of the central monad -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
set_option maxHeartbeats 600000

variable {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R) [F.Monoidal] [R.LaxMonoidal] [a.IsMonoidal]
attribute [local instance] MonoidalKleisli.ofAdjunction
local notation "T" => a.toMonad
local notation "K" => Monad.comparison a
local notation "M" => Mon.X (inducedUnitAlgebra a)
local notation "P" => rightModuleMonad (M)
variable [ProjectionFormula a]
attribute [local instance] centralMonad central_monoidal central_strength
open Functor.OplaxMonoidal Functor.Monoidal
set_option quotPrecheck false
local notation "s" => (centralIso a).hom
local notation "c" => (TensorFunctor.centralUnit a).half
set_option backward.isDefEq.respectTransparency false

variable (X Y : C)
local notation "E" => a.counit.app (𝟙_ D)

@[reassoc] theorem central_counit :
    F.map ((s).app X) ≫ a.counit.app (F.obj X) =
      δ F X (M) ≫ F.obj X ◁ (E) ≫ (ρ_ (F.obj X)).hom := by
  change F.map (freeToModule a X).f ≫ _ = _
  rw [freeToModule_eq,F.map_comp,assoc]
  erw [a.counit.naturality,projLeft_counit_assoc]
  rfl

def ls := ((P).η.app X ▷ (P).obj Y) ≫ μ (P).toFunctor X Y
def rs := ((P).obj X ◁ (P).η.app Y) ≫ μ (P).toFunctor X Y

theorem ls_eq : ls a X Y ≫ (s).app (X ⊗ Y) =
    (X ◁ (s).app Y) ≫ projLeft a X (F.obj Y) ≫ R.map (μ F X Y) := by
  unfold ls
  erw [assoc,tensor_change (centralIso a),whiskerRight_comp_tensorHom_assoc,(s).app_η]
  change (a.unit.app X ⊗ₘ (s).app Y) ≫ μ (F ⋙ R) X Y = _
  rw [comp_μ,left_eq,tensorHom_def',assoc,assoc]
  rfl

theorem rs_eq : rs a X Y ≫ (s).app (X ⊗ Y) =
    ((s).app X ▷ Y) ≫ projRight a (F.obj X) Y ≫ R.map (μ F X Y) := by
  unfold rs
  erw [assoc,tensor_change (centralIso a),whiskerLeft_comp_tensorHom_assoc,(s).app_η]
  change ((s).app X ⊗ₘ a.unit.app Y) ≫ μ (F ⋙ R) X Y = _
  rw [comp_μ,right_eq,MonoidalCategory.tensorHom_def,assoc,assoc]
  rfl

theorem transpose_left :
    F.map (ls a X Y ≫ (s).app _) ≫ a.counit.app (F.obj (X ⊗ Y)) =
      δ F X (Y ⊗ (M)) ≫ F.obj X ◁ (δ F Y (M) ≫ F.obj Y ◁ (E) ≫ (ρ_ _).hom) ≫ μ F X Y := by
  rw [ls_eq,F.map_comp,F.map_comp,assoc,assoc]
  erw [a.counit.naturality,projLeft_counit_assoc,← δ_natural_right_assoc,
    ← whiskerLeft_comp_assoc,central_counit]
  rfl

theorem transpose_right :
    F.map (rs a X Y ≫ (s).app _) ≫ a.counit.app (F.obj (X ⊗ Y)) =
      δ F (X ⊗ (M)) Y ≫ (δ F X (M) ≫ F.obj X ◁ (E) ≫ (ρ_ _).hom) ▷ F.obj Y ≫ μ F X Y := by
  rw [rs_eq,F.map_comp,F.map_comp,assoc,assoc]
  erw [a.counit.naturality,projRight_counit_assoc,← δ_natural_left_assoc,
    ← comp_whiskerRight_assoc,central_counit]
  rfl


attribute [local instance] component_iso

theorem left_canonical : ls a X Y = (α_ X Y (M)).inv := by
  apply (cancel_epi (α_ X Y (M)).hom).mp
  rw [Iso.hom_inv_id]
  apply (cancel_mono ((s).app (X ⊗ Y))).mp
  apply (a.homEquiv _ _).symm.injective
  erw [assoc,id_comp,Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,
    F.map_comp,assoc,transpose_left,central_counit,whiskerLeft_comp,assoc,
    ← Functor.OplaxMonoidal.associativity_assoc,whiskerLeft_comp,assoc]
  apply (cancel_epi (μ F (X ⊗ Y) (M))).mp
  apply (cancel_epi (μ F X Y ▷ F.obj (M))).mp
  simp only [μ_δ_assoc,whiskerRight_μ_δ_assoc]
  erw [← whisker_exchange_assoc, rightUnitor_naturality]
  monoidal

theorem exchange_canonical :
    exchange (P) X Y = (α_ X (M) Y).hom ≫ X ◁ ((c).β Y).hom := by
  let : IsIso (ls a X Y) := by rw [left_canonical]; infer_instance
  change rs a X Y ≫ inv (ls a X Y) = _
  rw [IsIso.comp_inv_eq]
  apply (cancel_mono ((s).app (X ⊗ Y))).mp
  apply (a.homEquiv _ _).symm.injective
  rw [assoc _ (ls a X Y)]
  erw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,transpose_right,
    F.map_comp,assoc,transpose_left,F.map_comp,assoc,← δ_natural_right_assoc,
    ← whiskerLeft_comp_assoc,TensorFunctor.cross_unit_counit_assoc,
    whiskerLeft_comp,assoc,← Functor.OplaxMonoidal.associativity_assoc]
  simp only [whiskerLeft_comp,comp_whiskerRight,assoc]
  monoidal

end CatLib.MonoidalEM
