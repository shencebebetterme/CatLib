/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:39:47 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.TensorCategory.Module.ProjectedSection

/-! # Forgetting an associative algebra in bimodules

The underlying actions are multiplication on either side by the internal
unit. An ambient separability section followed by the balanced quotient
is therefore linear for both actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits MonObj
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : Mon C}
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (M : Bimod A A) [MonObj M]

local notation "U" => Bimod.forget (A := A) (B := A)
local notation "B" => CategoryTheory.Functor.obj (U) M
local notation "u" => CategoryTheory.Functor.map (U) η[M]

theorem unit_mul_left : u ▷ B ≫ μ[B] = M.actLeft := by
  change u ▷ B ≫ Functor.LaxMonoidal.μ (U) M M ≫ (U).map μ[M] = _
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp, MonObj.one_mul]
  exact coequalizer.π_desc _ _

theorem unit_mul_right : B ◁ u ≫ μ[B] = M.actRight := by
  change B ◁ u ≫ Functor.LaxMonoidal.μ (U) M M ≫ (U).map μ[M] = _
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, MonObj.mul_one]
  exact coequalizer.π_desc _ _

/-- The forgetful lax monoidal functor on bimodules reflects separability,
without any separability assumption on `A`. -/
theorem separable_of_forget (h : IsSeparableAlgebraObject (B)) :
    IsSeparableAlgebraObject M := by
  obtain ⟨s, hs, split⟩ := h
  let q := bimoduleTensorQuotient A M M
  have lin : M.actLeft ≫ s ≫ q = A.X ◁ (s ≫ q) ≫ (M ⊗ M).actLeft := by
    erw [whiskerLeft_comp, Category.assoc, Bimod.TensorBimod.whiskerLeft_π_actLeft M M]
    change _ = A.X ◁ s ≫ (α_ A.X B B).inv ≫ M.actLeft ▷ B ≫ q
    erw [← unit_mul_left M, Category.assoc, reassoc_of% hs.1]
    erw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc]
    rfl
  have rin : M.actRight ≫ s ≫ q = (s ≫ q) ▷ A.X ≫ (M ⊗ M).actRight := by
    erw [comp_whiskerRight, Category.assoc, Bimod.TensorBimod.π_tensor_id_actRight M M]
    change _ = s ▷ A.X ≫ (α_ B B A.X).hom ≫ B ◁ M.actRight ≫ q
    erw [← unit_mul_right M, Category.assoc, reassoc_of% hs.2, whisker_exchange_assoc s u,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
    rfl
  let t : M ⟶ M ⊗ M := ⟨s ≫ q, lin, rin⟩
  let : (U).Faithful := ⟨fun e => Bimod.hom_ext _ _ e⟩
  let : Epi (Functor.LaxMonoidal.μ (U) M M) := coequalizer.π_epi ..
  exact separable_of_projected_section (U) M rfl s hs split t rfl

end CatLib.Bimodule
