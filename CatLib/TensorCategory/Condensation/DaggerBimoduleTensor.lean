/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:08:10 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.DaggerBimoduleQuotient
public import CatLib.CategoryTheory.Monoidal.TensorRepresentatives

/-! # Unitary relative tensor products of dagger bimodules

The two unit constraints on a balanced tensor product are the descended
actions. Both are unitary by the choice of representatives, without any
braiding or commutativity on the ambient tensor category or the Q-system.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsNormalizedQSystem
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [UnitaryMonoidalCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A : C} [MonObj A] (h : IsNormalizedQSystem A)
local notation "𝒜" => Mon.mk A
local notation "DM" => h.daggerBimodule.FullSubcategory

/-- Use the regular bimodule and coisometrically normalized balanced quotients. -/
def bimoduleTensorRepresentatives : TensorRepresentatives h.daggerBimodule.ι where
  tensor M N := (h.exists_coisometric_bimodule_tensor M N).choose
  tensorIso M N := (h.exists_coisometric_bimodule_tensor M N).choose_spec.choose
  unit := ⟨𝟙_ (Bimod (𝒜) (𝒜)), (h.daggerBimodule_iff _).mpr ⟨h.special, h.special⟩⟩
  unitIso := Iso.refl _

instance daggerBimoduleMonoidal : MonoidalCategory DM := h.bimoduleTensorRepresentatives.monoidal
instance daggerBimoduleInclusionMonoidal : h.daggerBimodule.ι.Monoidal :=
  h.bimoduleTensorRepresentatives.functorMonoidal

/-- The carrier functor from dagger bimodules. -/
abbrev daggerBimoduleForget : DM ⥤ C :=
  h.daggerBimodule.ι ⋙ Bimod.forget (𝒜) (B := (𝒜))

instance daggerBimoduleForgetFaithful : h.daggerBimoduleForget.Faithful where
  map_injective p := ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ p)

theorem bimodule_tensorator_coisometry (M N : DM) :
    IsCoisometry (Functor.LaxMonoidal.μ h.daggerBimoduleForget M N) :=
  (h.exists_coisometric_bimodule_tensor M N).choose_spec.choose_spec

/-- The carrier functor detects the adjoints and the unitary tensor constraints. -/
instance unitaryBimoduleMonoidal : UnitaryMonoidalCategory DM := by
  let J := h.daggerBimodule.ι
  let U := Bimod.forget (𝒜) (B := (𝒜))
  apply UnitaryMonoidalCategory.ofCoisometricComposite J U
    (fun _ => rfl) h.bimodule_tensorator_coisometry
  · exact IsCoisometry.id _
  · intro M
    change IsCoisometry (coequalizer.π _ _ ≫ coequalizer.desc _ _)
    rw [coequalizer.π_desc]
    exact ((h.daggerBimodule_iff _).mp M.property).1
  · intro M
    change IsCoisometry (coequalizer.π _ _ ≫ coequalizer.desc _ _)
    rw [coequalizer.π_desc]
    exact ((h.daggerBimodule_iff _).mp M.property).2

end CatLib.IsNormalizedQSystem
