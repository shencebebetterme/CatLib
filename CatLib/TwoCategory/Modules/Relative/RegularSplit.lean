/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:12:13 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Basic
public import CatLib.TensorCategory.Module.RegularBimoduleCenterLinear
public import CatLib.FusionCategory.Center.Fusion

/-! # The endomorphisms of the regular bimodule

Evaluation at the tensor unit identifies the regular bimodule endomorphisms
with the Drinfeld center. In characteristic zero, this makes every nonzero
2-cell into the identity split, independently of any semisimplicity theorem
for the other hom categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]

local notation "R" => regular k C
local notation "B" => BimoduleFunctor C C C C

/-- A regular bimodule endofunctor is automatically linear and exact. -/
instance regularInclusionIsEquivalence :
    (rightExactBimoduleFunctor k C C C C).ι.IsEquivalence where
  essSurj := ⟨fun F => by
    let (X : C) := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
    exact ⟨⟨F, (exact_of_all_projective F.toFunctor).2,
      BimoduleFunctor.regularFunctor_linear C k F⟩, ⟨Iso.refl F⟩⟩⟩

/-- The center describes all right exact linear endomorphisms of the
regular bimodule. -/
def regularEndEquivalence : (R ⟶ R) ≌ Center C :=
  (rightExactBimoduleFunctor k C C C C).ι.asEquivalence.trans
    ((mopEquiv B).trans (BimoduleFunctor.regularCenterEquivalence C).symm)

instance : (regularEndEquivalence k C).functor.Additive := by
  change ((rightExactBimoduleFunctor k C C C C).ι ⋙ mopFunctor B ⋙
    (BimoduleFunctor.regularCenterEquivalence C).inverse).Additive
  infer_instance

instance : (regularEndEquivalence k C).functor.Linear k := by
  change ((rightExactBimoduleFunctor k C C C C).ι ⋙ mopFunctor B ⋙
    (BimoduleFunctor.regularCenterEquivalence C).inverse).Linear k
  infer_instance

/-- The identity 1-cell corresponds to the central unit. -/
def regularEndUnitIso : (regularEndEquivalence k C).functor.obj (𝟙 R) ≅ 𝟙_ (Center C) :=
  (Functor.Monoidal.εIso (BimoduleFunctor.regularCenterEquivalence C).inverse).symm

/-- The regular bimodule has simple identity 1-cell. -/
theorem simple_regular_id : Simple (𝟙 R) := by
  let := FusionCategory.simpleUnit k (C := C)
  let : Simple ((regularEndEquivalence k C).functor.obj (𝟙 R)) :=
    Simple.of_iso (regularEndUnitIso k C)
  exact (regularEndEquivalence k C).functor.simple_of_simple_obj _

attribute [local instance] FusionCenter.centerRigid

/-- In characteristic zero, any nonzero bimodule transformation into
the regular identity admits a section by semisimplicity of the center. -/
theorem split_to_regular_id [IsAlgClosed k] [CharZero k] {F : R ⟶ R}
    (v : F ⟶ 𝟙 R) (h : v ≠ 0) : ∃ u, u ≫ v = 𝟙 _ := by
  let := FusionCategory.center k C
  let G := (regularEndEquivalence k C).functor
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit k
  let : Simple (G.obj (𝟙 R)) := Simple.of_iso (regularEndUnitIso k C)
  let : Projective (G.obj (𝟙 R)) :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  have hn : G.map v ≠ 0 := fun hv => h (G.map_injective (hv.trans (G.map_zero _ _).symm))
  let : Epi (G.map v) := epi_of_nonzero_to_simple hn
  let t := Projective.factorThru (𝟙 (G.obj (𝟙 R))) (G.map v)
  refine ⟨G.preimage t, G.map_injective ?_⟩
  rw [G.map_comp, G.map_preimage, G.map_id]
  exact Projective.factorThru_comp _ _

end CatLib.FiniteSemisimpleBimoduleCategory
