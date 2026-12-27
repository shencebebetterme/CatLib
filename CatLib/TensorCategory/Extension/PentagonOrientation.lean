/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:42:29 +08:00
-/
module

public import CatLib.TensorCategory.Extension.FourthObstruction

/-! # Reversing the pentagon ratio

CatLib records the long path as a scalar times the short path. Recording
the short path as a scalar times the long path, as in quantum-topology
R1133, inverts every coefficient and negates its fourth cohomology class.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u

namespace IsFourCocycle
open groupCohomology
variable {G A : Type u} [Group G] [CommGroup A] {ω : G → G → G → G → A}

theorem inv (h : IsFourCocycle ω) : IsFourCocycle ω⁻¹ := by
  intro a b c d e
  simpa only [Pi.inv_apply, mul_inv] using congrArg Inv.inv (h a b c d e)

theorem inv_class (h : IsFourCocycle ω) :
    h.inv.cohomologyClass = -h.cohomologyClass := by
  unfold cohomologyClass
  rw [← map_neg (π (trivialAssociatorCoefficients G A) 4).hom]
  apply congrArg
  apply (ModuleCat.mono_iff_injective (iCocycles (trivialAssociatorCoefficients G A) 4)).mp inferInstance
  erw [iCocycles_mk, map_neg, iCocycles_mk]
  rfl

end IsFourCocycle

namespace TensorReassociation.GradedStructure
variable {k G : Type u} [Field k] [Group G] {C : Type*}
  [Category* C] [Preadditive C] [Linear k C] {A : TensorReassociation C}
  {D : A.GradedStructure k G} {ω : G → G → G → G → kˣ}

local infixr:70 " ⊗ " => A.tensor
local infixr:81 " ◁ " => A.left
local infixl:81 " ▷ " => A.right

/-- The ratio of the short path to the long one represents the negative
of the native obstruction. -/
theorem HasDefect.short_eq (h : D.HasDefect ω) :
    ∃ (ξ : G → G → G → G → kˣ) (p : IsFourCocycle ξ),
      p.cohomologyClass = -h.obstruction₄ ∧
      ∀ W X Y Z : C, A.α (W ⊗ X) Y Z ≫ A.α W X (Y ⊗ Z) =
        ξ (D.grade W) (D.grade X) (D.grade Y) (D.grade Z) •
         (A.α W X Y ▷ Z ≫ A.α W (X ⊗ Y) Z ≫ W ◁ A.α X Y Z) := by
  refine ⟨ω⁻¹,h.cocycle.inv,h.cocycle.inv_class,fun W X Y Z => ?_⟩
  rw [h W X Y Z]
  exact (inv_smul_smul _ _).symm

end TensorReassociation.GradedStructure
end CatLib
