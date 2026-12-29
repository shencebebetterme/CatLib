/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:58 +08:00
-/
module

public import CatLib.Models.RepD10.Marking
public import CatLib.Models.RepD10.Obstruction
public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Tensor equivalence of dihedral categories

Exchanging the two doublets inverts the associator parameter. This
exhausts the freedom to relabel a tensor equivalence. The obstruction
from the reverse hexagon then excludes every nontrivial parameter
from the image of the braided forgetful map.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD10
open CategoryTheory MonoidalCategory FSymbol Symbols TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace Marking
variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

/-- The second possible numbering of the same category. -/
def exchanged (Q : Marking C) : Marking C := classification.reindex Q swap swap_iff

@[simp] theorem parameter_exchanged (Q : Marking C) :
    (Q.exchanged.parameter : ℂ) = (Q.parameter : ℂ)⁻¹ :=
  (classification.parameter_reindex Q swap swap_iff).trans (phase_swap _)

/-- Every tensor equivalence either preserves both doublets or exchanges them. -/
theorem tensor_iff_based (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ Q.BasedEquivalent R ∨ Q.BasedEquivalent R.exchanged := by
  rw [classification.tensor_iff_reindex Q R]
  constructor
  · rintro ⟨f,rel,obj⟩
    rcases (relabel_iff f).mp rel with rfl|rfl
    · exact .inl obj
    · exact .inr obj
  · rintro (h|h)
    · exact ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,h⟩
    · exact ⟨swap,swap_iff,h⟩

theorem tensor_iff_parameter (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ (Q.parameter : ℂ) = R.parameter ∨
      (Q.parameter : ℂ) = (R.parameter : ℂ)⁻¹ := by
  rw [Q.tensor_iff_based R,Q.based_iff_parameter R,Q.based_iff_parameter R.exchanged,
    Subtype.ext_iff,Subtype.ext_iff,R.parameter_exchanged]

theorem tensor_iff (Q : Marking C) (z : Root) :
    IsTensorEquivalent ℂ C (TensorModel z) ↔ (Q.parameter : ℂ) = z ∨
      (Q.parameter : ℂ) = (z : ℂ)⁻¹ := by
  rw [Q.tensor_iff_parameter (tensorMarking z),parameter_tensorMarking]

theorem tensor (Q : Marking C) : IsTensorEquivalent ℂ C (TensorModel Q.parameter) :=
  (Q.tensor_iff _).mpr (.inl rfl)

theorem untwisted (Q : Marking C) [BraidedCategory C] : (Q.parameter : ℂ) = 1 := by
  have a := Q.presentation.basis.rSymbol_hexagon
  have b := Q.presentation.basis.rSymbolInv_hexagon
  rw [Q.presentation.assoc] at a b
  exact Symbols.untwisted Q.parameter.property a b Q.presentation.basis.isInverseBraiding

end Marking

/-- The fifth roots classify the actual models up to simultaneous inversion. -/
theorem tensor_iff (z w : Root) :
    IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ (z : ℂ) = w ∨
      (z : ℂ) = (w : ℂ)⁻¹ := by
  rw [(tensorMarking z).tensor_iff w,parameter_tensorMarking]

theorem nonbraidable (z : Root) (h : (z : ℂ) ≠ 1) : IsEmpty (BraidedCategory (TensorModel z)) :=
  ⟨fun _ => h (by simpa using (tensorMarking z).untwisted)⟩

end CatLib.RepD10
