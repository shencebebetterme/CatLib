/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:49:58 +08:00
-/
module

public import CatLib.TensorCategory.Extension.Lift

/-! # Trivial outer actions

The constant identity functor admits the canonical comparison by the
functorial unitor. This gives a lift and a direct computation `O₃(1) = 0`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace BraidedAutEquivClass
universe u v
variable (k G C : Type*) [Field k] [Group G] [Category* C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- Choose `𝟭 C` in every degree of the trivial homomorphism. -/
def trivialRepresentatives : Representatives (1 : G →* BraidedAutEquivClass k C) where
  T _ := LinearBraidedEquivalence.refl
  represents _ := rfl

/-- Compose two identities by the canonical functor unitor. -/
def trivialComparisons : (trivialRepresentatives k G C).Comparisons where
  iso _ _ := (𝟭 C).leftUnitor
  monoidal _ _ := inferInstanceAs (𝟭 C).leftUnitor.hom.IsMonoidal

/-- Both composites have identity components at every object. -/
theorem trivial_associative : (trivialComparisons k G C).Associative := by
  intro a b c
  apply Iso.ext
  ext X
  change 𝟙 X ≫ (𝟙 X ≫ eqToHom (congrArg (fun _ : G => X) (mul_assoc a b c))) =
    𝟙 X ≫ 𝟙 X ≫ 𝟙 X
  rfl

/-- The identity outer action has vanishing obstruction in `H³`. -/
@[simp] theorem obstruction₃_one (k : Type*) [Field k] (G : Type (max u v)) [Group G]
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] :
    obstruction₃ (1 : G →* BraidedAutEquivClass k C) = 0 :=
  (obstruction₃_eq_zero_iff (trivialRepresentatives k G C)).mpr
    ⟨trivialComparisons k G C, trivial_associative k G C⟩

end BraidedAutEquivClass
end CatLib
