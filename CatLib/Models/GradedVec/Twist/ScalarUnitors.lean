/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:58:21 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ScalarAssociator

/-! # The unit comparison for a reconstructed associator

Once the associator is fixed, the triangle determines both unitors from their
value at the tensor unit. For scalar endomorphisms this leaves a single factor
s ∈ kˣ, absorbed into the unit comparison of the reconstructed tensor functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory

/-- Two pairs of unitors for the same associator that differ by s at the right
unitor of 𝟙 differ by s at every left and right unitor. -/
theorem unitors_smul_of_triangle {k : Type*} [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (a : ∀ X Y : C, (X ⊗ 𝟙_ C) ⊗ Y ≅ X ⊗ (𝟙_ C ⊗ Y))
    {l l' : ∀ X : C, 𝟙_ C ⊗ X ⟶ X} {r r' : ∀ X : C, X ⊗ 𝟙_ C ⟶ X}
    (t : ∀ X Y, (a X Y).hom ≫ X ◁ l Y = r X ▷ Y)
    (t' : ∀ X Y, (a X Y).hom ≫ X ◁ l' Y = r' X ▷ Y)
    (s : k) (hs : r (𝟙_ C) = s • r' (𝟙_ C)) :
    (∀ X, l X = s • l' X) ∧ (∀ X, r X = s • r' X) := by
  let : (tensorLeft (𝟙_ C)).Faithful := Functor.Faithful.of_iso (leftUnitorNatIso C).symm
  let : (tensorRight (𝟙_ C)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso C).symm
  have left (Y : C) : l Y = s • l' Y := by
    apply (tensorLeft (𝟙_ C)).map_injective
    apply (cancel_epi (a (𝟙_ C) Y).hom).mp
    change _ ≫ 𝟙_ C ◁ l Y = _ ≫ 𝟙_ C ◁ (s • l' Y)
    rw [t, hs, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, t']
  refine ⟨left, fun X => (tensorRight (𝟙_ C)).map_injective ?_⟩
  change r X ▷ 𝟙_ C = (s • r' X) ▷ 𝟙_ C
  rw [← t, left, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, t', MonoidalLinear.smul_whiskerRight]

namespace GradedVec
universe u
variable {k G : Type u} [Field k] [Group G]
local notation "V" => GradedVec k G

/-- The left unit constraint of Vec_G^ω, viewed on the ordinary convolution bifunctor. -/
def finiteTwistLeft (w : G → G → G → kˣ) (X : V) : 𝟙_ V ⊗ X ≅ X :=
  ObjectProperty.isoMk (IsFinite k G) (twistLeftUnitor w X.obj)

/-- The right unit constraint of Vec_G^ω, viewed on the ordinary convolution bifunctor. -/
def finiteTwistRight (w : G → G → G → kˣ) (X : V) : X ⊗ 𝟙_ V ≅ X :=
  ObjectProperty.isoMk (IsFinite k G) (twistRightUnitor w X.obj)

variable {C : Type*} [Category* C] [MonoidalCategory C] (F : GradedVec k G ⥤ C) [F.Full] [F.Faithful]
  (ε : 𝟙_ C ≅ F.obj (𝟙_ (GradedVec k G))) (μ : curriedTensorPre F ≅ curriedTensorPost F)

/-- A single scalar s relates both transported unitors to the standard unitors
of the cocycle twist, on every graded object. -/
theorem exists_unitorScalar :
    ∃ s : kˣ, (∀ X, (TensorComparison.leftUnitor F ε μ X).hom = (s : k) • (finiteTwistLeft (associatorScalar F μ) X).hom) ∧
      (∀ X, (TensorComparison.rightUnitor F ε μ X).hom = (s : k) • (finiteTwistRight (associatorScalar F μ) X).hom) := by
  let w := associatorScalar F μ
  obtain ⟨s, hs⟩ := exists_unit_smul_iso
    (bijective_algebraMap_end_of_iso (ρ_ (𝟙_ V)).symm (unit_scalars k G))
    (TensorComparison.rightUnitor F ε μ (𝟙_ V)) (finiteTwistRight w (𝟙_ V))
  refine ⟨s, unitors_smul_of_triangle (fun X Y => TensorComparison.associator F μ X (𝟙_ V) Y)
    (TensorComparison.triangle F ε μ) (fun X Y => ?_) (s : k) hs⟩
  rw [associator_eq_twist F ε μ]
  exact (twistedMonoidal k G w (associatorScalar_isCocycle F ε μ)).triangle X Y

end GradedVec
end CatLib
