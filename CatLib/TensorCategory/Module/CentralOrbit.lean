/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:22:50 +08:00
-/
module

public import CatLib.TensorCategory.Center.Adjunction
public import Mathlib.CategoryTheory.Monoidal.Action.Opposites
public import CatLib.TensorCategory.Module.DoubleDualOrbit
public import CatLib.TensorCategory.Module.AdjointLineator

/-! # The central induction end on a right module

The ordinary end representing `X ⊗ − ⟶ − ⊗ Y` also represents natural
families `m ⊙ᵣ d ⟶ p ⊙ᵣ (d ⊗ Y)`. The left module adjoint of the orbit
at `p` makes the reduction to the regular module transparent.

See Kong–Zheng, *The center functor is fully faithful*, §3,
and quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory Category MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
open ModuleAdjunction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C]
    [MonoidalRightAction C M]

def rightOrbit (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalRightAction C M]
    (m : M) : C ⥤ M := mopFunctor C ⋙ actionRight Cᴹᵒᵖ m

def mopEquivNat (F G : C ⥤ C) :
    (F ⟶ G) ≃ (F ⋙ mopFunctor C ⟶ G ⋙ mopFunctor C) where
  toFun f := Functor.whiskerRight f (mopFunctor C)
  invFun f := ⟨fun X => (f.app X).unmop, fun X Y g => congrArg Quiver.Hom.unmop (f.naturality g)⟩

variable [RigidCategory C] {L : M ⥤ Cᴹᵒᵖ} {p : M} (a : L ⊣ actionRight Cᴹᵒᵖ p) (m : M)
local notation "O" => actionRight Cᴹᵒᵖ p

local instance act : (O).LeftLinear Cᴹᵒᵖ := (actionRightModuleFunctor (C := Cᴹᵒᵖ) p).linear


/-- The orbit adjunction intertwines all translates of a generator. -/
def orbitComparison :
    rightOrbit C m ⋙ L ≅ tensorLeft (L.obj m).unmop ⋙ mopFunctor C :=
  letI := leftAdjointLinear (C := Cᴹᵒᵖ) a
  NatIso.ofComponents (fun d => (μₗIso L (mop d) m).symm)
    (fun g => δₗ_naturality_left L g.mop m)

variable (P : Presentation C) (Y : C)

/-- Represent families of maps between two right orbits. -/
def orbitEquiv :
    (m ⟶ p ⊙ᵣ P.obj Y) ≃ (rightOrbit C m ⟶ tensorRight Y ⋙ rightOrbit C p) :=
  (a.homEquiv m (mop (P.obj Y))).symm.trans <|
    (unmopHomEquiv _ _).trans <|
      (P.homEquiv (L.obj m).unmop Y).trans <|
        (mopEquivNat _ _).trans <|
          ((orbitComparison a m).symm.homCongr (Iso.refl (tensorRight Y ⋙ mopFunctor C))).trans <|
            (a.whiskerRight C).homEquiv (rightOrbit C m) (tensorRight Y ⋙ mopFunctor C)

theorem orbitEquiv_app (f : m ⟶ p ⊙ᵣ P.obj Y) (d : C) :
    (orbitEquiv a m P Y f).app d =
      f ⊵ᵣ d ≫ (αᵣ p (P.obj Y) d).inv ≫ p ⊴ᵣ (P.ev Y).app d := by
  let j := (a.homEquiv m (mop (P.obj Y))).symm f
  let s := Functor.whiskerRight
    (P.homEquiv (L.obj m).unmop Y j.unmop) (mopFunctor C)
  change ((a.whiskerRight C).unit.app (rightOrbit C m)).app d ≫ (O).map (((orbitComparison a m).hom ≫ s ≫ 𝟙 _).app d) = _
  rw [Adjunction.whiskerRight_unit_app_app, comp_id]
  change a.unit.app (mop d ⊙ₗ m) ≫ (O).map (colineator a (mop d) m ≫
    ((P.homEquiv (L.obj m).unmop Y j.unmop).app d).mop) = _
  rw [P.homEquiv_app]
  change a.unit.app _ ≫ (O).map (colineator a (mop d) m ≫
    ((mop d) ⊴ₗ j ≫ ((P.ev Y).app d).mop)) = _
  rw [(O).map_comp, unit_colineator_assoc, (O).map_comp,
    ← μₗ_naturality_right_assoc, ← actionHomRight_comp_assoc]
  rw [← Adjunction.homEquiv_unit, show a.homEquiv _ _ j = f from (a.homEquiv _ _).apply_symm_apply f]
  rfl

/-- Move the last tensor factor from the orbit parameter to the value. -/
def orbitShift (p : M) (Y : C) :
    tensorRight Y ⋙ rightOrbit C p ≅ rightOrbit C p ⋙ MonoidalRightAction.actionRight M Y :=
  NatIso.ofComponents (fun d => αᵣ p d Y) (by
    intro X X' h
    change p ⊴ᵣ (h ▷ Y) ≫ _ = _ ≫ (p ⊴ᵣ h) ⊵ᵣ Y
    rw [MonoidalRightAction.actionHomRight_whiskerRight, assoc, assoc, Iso.inv_hom_id, comp_id])

def translateEquiv : (m ⟶ p ⊙ᵣ P.obj Y) ≃
    (rightOrbit C m ⟶ rightOrbit C p ⋙ MonoidalRightAction.actionRight M Y) :=
  (orbitEquiv a m P Y).trans ((Iso.refl _).homCongr (orbitShift p Y))

local notation "Z" => centralInductionObj P Y

theorem translateEquiv_app (f : m ⟶ p ⊙ᵣ P.obj Y) (d : C) :
    (translateEquiv a m P Y f).app d =
      f ⊵ᵣ d ≫ (αᵣ p (P.obj Y) d).inv ≫ p ⊴ᵣ ((Z).2.β d).hom ≫
        (αᵣ p d (P.obj Y)).hom ≫ (p ⊙ᵣ d) ⊴ᵣ endCounit P Y := by
  change 𝟙 _ ≫ (orbitEquiv a m P Y f).app d ≫ (αᵣ p d Y).hom = _
  have hc : ((Z).2.β d).hom ≫ d ◁ endCounit P Y = (P.ev Y).app d :=
    crossing_endCounit P (Z).2 (endCrossing_evaluation P Y) d
  rw [id_comp, orbitEquiv_app, ← hc, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.whiskerRight_actionHomLeft]
  simp only [assoc, Iso.inv_hom_id, comp_id]
  rfl

end CatLib.CentralEnd
