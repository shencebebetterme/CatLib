/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 10:52:55 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Reconstruction
public import CatLib.TensorCategory.ExactSequence.Central.Recovery
public import CatLib.FusionCategory.Dimension.Dominant

/-! # Dominant functors of fusion categories and connected central algebras -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace CentralMonObj
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : C) [MonObj A] [CentralMonObj A]
local notation "T" => rightModuleMonad A
local notation "J" => Monad.free (T)

omit [CentralMonObj A] in
theorem semisimple_of_retracts (s : FreeRetracts k A) (M : RightModules A) :
    IsFiniteSemisimple M := by
  have proj (Q : RightModules A) : Projective Q := by
    obtain ⟨X,⟨r⟩⟩ := s Q
    let := (T).adj.map_projective X
      (projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X)
    exact r.projective
  exact semisimple_of_split_sequences (fun S hs _ => by
    let := proj S.X₃
    exact ⟨hs.splittingOfProjective⟩) (HasFiniteLength.of_faithful_exact k (T).forget M)

@[instance_reducible] def fusionOfRetracts (s : FreeRetracts k A)
    (h : Module.finrank k (𝟙_ C ⟶ A) = 1) : FusionCategory k (RightModules A) := by
  let := rigidOfRetracts k A s
  let := monoidalPreadditive A
  let := monoidalLinear k A
  let := tensorOfConnected k A h
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A
  let : IsFusionCategory k (RightModules A) := {
    semisimple := semisimple_of_retracts k A s }
  exact FusionCategory.ofExisting k _

end CentralMonObj

universe v
namespace TensorFunctor
variable (k : Type*) [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] {F : C ⥤ D}
    [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "K" => modules a
local notation "T" => rightModuleMonad (A)
local notation "J" => Monad.free (T)

omit [F.Monoidal] in
include k a in
theorem exactRight : PreservesFiniteColimits R := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  let (Y : D) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  exact (exact_of_all_projective R).2

theorem induced_retracts (d : DominantBySubobjects F) : CentralMonObj.FreeRetracts k (A) := by
  let := (DominantBySubobjects.iff_right k a).mp d
  let := exactRight k a
  let := modules_equivalence a
  intro M
  let Y := (K).objPreimage M
  let : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  let p := a.counit.app Y
  let r : Retract Y (F.obj (R.obj Y)) :=
    ⟨Projective.factorThru (𝟙 _) p,p,Projective.factorThru_comp _ _⟩
  exact ⟨R.obj Y,⟨(Retract.ofIso ((K).objObjPreimageIso M).symm).trans
    ((r.map (K)).trans (Retract.ofIso (freeIso a (R.obj Y)).symm))⟩⟩

end TensorFunctor
end CatLib
