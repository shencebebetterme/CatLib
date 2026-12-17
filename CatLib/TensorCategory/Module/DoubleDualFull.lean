/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:53:48 +08:00
-/
module

public import CatLib.TensorCategory.Module.DoubleDualDensity
public import CatLib.TensorCategory.Module.DoubleDualOrbit

/-! # Full faithfulness by descent (EGNO 7.12.11)

A transformation between translations can be evaluated on the rank-one
module functors associated to `H : M → C`. When `H(s) ↠ 𝟙`, the resulting
morphism on `X ⊗ H(s)` descends to `X`. A faithful orbit detects vanishing
on the kernel. The counit of its left adjoint supplies the required epi.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (m : M) [(actionRight C m).Faithful]

local notation "K" => doubleDualAction k C M

include m in
/-- A single faithful orbit detects equality of translations. -/
theorem doubleDualFaithfulOfFaithfulOrbit : (K).Faithful where
  map_injective h :=
    (actionRight C m).map_injective (congrArg (fun a => a.unmop.hom.hom.app m) h)

variable {X Y : C}

include m in
/-- To lift an equivariant transformation it is enough to lift it after
an epimorphism on its source. Kernel vanishing is tested at `m`. -/
theorem exists_translation_of_epi {A : C} (p : A ⟶ X) [Epi p] (g : A ⟶ Y)
    (a : (K).obj X ⟶ (K).obj Y)
    (e : ∀ t : M, g ⊵ₗ t = p ⊵ₗ t ≫ a.unmop.hom.hom.app t) :
    ∃ f : X ⟶ Y, (K).map f = a := by
  have vanish : kernel.ι p ≫ g = 0 := by
    apply (actionRight C m).map_injective
    rw [Functor.map_comp, Functor.map_zero]
    change (kernel.ι p) ⊵ₗ m ≫ g ⊵ₗ m = 0
    rw [e, ← comp_actionHomLeft_assoc, kernel.condition]
    change (actionRight C m).map (0 : kernel p ⟶ X) ≫ a.unmop.hom.hom.app m = 0
    rw [Functor.map_zero, zero_comp]
  refine ⟨Abelian.epiDesc p g vanish, ?_⟩
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext t
  apply (cancel_epi ((actionRight C t).map p)).mp
  change p ⊵ₗ t ≫ (Abelian.epiDesc p g vanish) ⊵ₗ t = p ⊵ₗ t ≫ a.unmop.hom.hom.app t
  rw [← comp_actionHomLeft, Abelian.comp_epiDesc, e]

section RankOne

variable {k} (H : RightExactModuleFunctor C M C k) {s : M}
  (p : H.obj.toFunctor.obj s ⟶ 𝟙_ C)
local notation "L" => H.obj.toFunctor

/-- Rank-one naturality identifies the component on the epimorphic
presentation of `X`. This formula works for an arbitrary map to the unit. -/
theorem rankOne_comm_unit (a : (K).obj X ⟶ (K).obj Y) (t : M) :
    ((μₗ L X s ≫ (L).map (a.unmop.hom.hom.app s) ≫ δₗ L Y s) ≫
      Y ◁ p ≫ (ρ_ Y).hom) ⊵ₗ t =
    (X ◁ p ≫ (ρ_ X).hom) ⊵ₗ t ≫ a.unmop.hom.hom.app t := by
  let r := p ⊵ₗ t ≫ (λₗ[C] t).hom
  have nat := a.unmop.hom.hom.naturality r
  change X ⊴ₗ r ≫ a.unmop.hom.hom.app t =
    a.unmop.hom.hom.app ((L).obj s ⊙ₗ t) ≫ Y ⊴ₗ r at nat
  apply (cancel_epi (αₗ X ((L).obj s) t).inv).mp
  calc
    _ = ((αₗ X ((L).obj s) t).inv ≫
          (μₗ L X s ≫ (L).map (a.unmop.hom.hom.app s) ≫ δₗ L Y s) ⊵ₗ t ≫
          (αₗ Y ((L).obj s) t).hom) ≫ Y ⊴ₗ r := by simp [r]
    _ = _ := by rw [rankOne_comm, ← nat]; simp [r]

include m in
/-- An epimorphic presentation of the tensor unit by one module functor
suffices in the presence of a faithful orbit. -/
theorem doubleDualFullOfEpi [Epi p] : (K).Full where
  map_surjective {X Y} a := by
    let q := (tensorLeft X).map p ≫ (ρ_ X).hom
    let : Epi q := epi_comp _ _
    exact exists_translation_of_epi k m q _ a (rankOne_comm_unit H p a)

end RankOne

variable [MonoidalPreadditive C] [MonoidalLinear k C] [FiniteAbelianCategory k C]

/-- Full faithfulness of the canonical functor in EGNO 7.12.11 from
a faithful orbit, with no splitting or separability assumption. -/
def doubleDualFullyFaithfulOfFaithfulOrbit : (K).FullyFaithful := by
  let := doubleDualFaithfulOfFaithfulOrbit (C := C) k m
  let := doubleDualFullOfEpi (C := C) m (orbitLeftAdjoint k m) (orbitCounit k m (𝟙_ C))
  exact Functor.FullyFaithful.ofFullyFaithful _

end CatLib.DualModuleCategory
