/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:12:31 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Galois

/-! # Separability from the categorical Galois isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace GaloisAlgebra
open MonObj
variable {C G : Type*} [Category* C] [MonoidalCategory C] [Group G]
    [Finite G] [Abelian C] [MonoidalPreadditive C] (A : Mon C) (ρ : G →* End A)
    [IsIso (canonicalMap A ρ)]
local notation "X" => A.X
local notation "f" => canonicalMap A ρ
local notation "t" => actHom A ρ

def sectionMap : X ⟶ X ⊗ X := biproduct.ι (fun _ : G => X) 1 ≫ inv (f)

omit [MonoidalPreadditive C] in
theorem section_component (g : G) :
    sectionMap A ρ ≫ X ◁ t g ≫ μ[X] =
      biproduct.ι (fun _ : G => X) 1 ≫ biproduct.π _ g := by
  rw [← canonicalMap_π,sectionMap,assoc,IsIso.inv_hom_id_assoc]

omit [MonoidalPreadditive C] in
theorem section_mul : sectionMap A ρ ≫ μ[X] = 𝟙 _ := by
  simpa only [actHom_one,whiskerLeft_id,id_comp,biproduct.ι_π_self] using section_component A ρ 1

include ρ in
theorem separable : IsSeparableAlgebraObject X := by
  let s := sectionMap A ρ
  refine ⟨s,⟨?_,?_⟩,section_mul A ρ⟩
  · apply (cancel_mono (f)).mp
    apply biproduct.hom_ext
    intro g
    simp only [s,assoc,canonicalMap_π]
    rw [← whisker_exchange_assoc,MonObj.mul_assoc,← associator_inv_naturality_right_assoc,
      Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc X (X ◁ t g),← whiskerLeft_comp_assoc,section_component]
    by_cases h : (1 : G) = g
    · subst g
      simp
    · simp [biproduct.ι_π_ne _ h]
  · apply (cancel_mono (f)).mp
    apply biproduct.hom_ext
    intro g
    simp only [s,assoc,canonicalMap_π]
    rw [← whiskerLeft_comp_assoc X μ[X] (t g),IsMonHom.mul_hom (t g),MonoidalCategory.tensorHom_def,
      whiskerLeft_comp,whiskerLeft_comp,assoc,assoc,← associator_naturality_middle_assoc,
      ← associator_naturality_right_assoc,← MonObj.mul_assoc,← comp_whiskerRight_assoc,
      whisker_exchange_assoc,← comp_whiskerRight_assoc,assoc (sectionMap A ρ),section_component]
    by_cases h : (1 : G) = g
    · subst g
      simp
    · simp [biproduct.ι_π_ne _ h]

end GaloisAlgebra
end CatLib
