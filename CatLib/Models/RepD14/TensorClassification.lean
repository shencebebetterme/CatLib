/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:19:59 +08:00
-/
module

public import CatLib.Models.RepD14.Marking
public import CatLib.Models.RepD14.Obstruction
public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Tensor equivalences for the order-fourteen dihedral rule

The three possible cyclic orders of the first doublet act on the marked
parameter by the powers 1, 4 and 2. The mixed hexagons restrict the
braidable models to the orbit of the trivial root.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepD14
open CategoryTheory MonoidalCategory FSymbol Symbols TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

namespace Marking
variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

def rotated (Q : Marking C) : Marking C := classification.reindex Q rotation rotation_iff

def counter (Q : Marking C) : Marking C := classification.reindex Q rotation.symm counter_iff

@[simp] theorem parameter_rotated (Q : Marking C) :
    (Q.rotated.parameter : ℂ) = (Q.parameter : ℂ) ^ 4 :=
  (classification.parameter_reindex Q rotation rotation_iff).trans (phase_rotation _)

@[simp] theorem parameter_counter (Q : Marking C) :
    (Q.counter.parameter : ℂ) = (Q.parameter : ℂ) ^ 2 :=
  (classification.parameter_reindex Q rotation.symm counter_iff).trans (phase_counter _)

theorem tensor_iff_based (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔
      Q.BasedEquivalent R ∨ Q.BasedEquivalent R.counter ∨ Q.BasedEquivalent R.rotated := by
  rw [classification.tensor_iff_reindex Q R]
  constructor
  · rintro ⟨f,rel,obj⟩
    rcases (relabel_iff f).mp rel with rfl|rfl|rfl
    · exact .inl obj
    · exact .inr (.inr obj)
    · exact .inr (.inl obj)
  · rintro (h|h|h)
    · exact ⟨Equiv.refl _,fun _ _ _ => Iff.rfl,h⟩
    · exact ⟨rotation.symm,counter_iff,h⟩
    · exact ⟨rotation,rotation_iff,h⟩

theorem tensor_iff_parameter (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ (Q.parameter : ℂ) = R.parameter ∨
      (Q.parameter : ℂ) = (R.parameter : ℂ) ^ 2 ∨
      (Q.parameter : ℂ) = (R.parameter : ℂ) ^ 4 := by
  rw [Q.tensor_iff_based R,Q.based_iff_parameter R,Q.based_iff_parameter R.counter,
    Q.based_iff_parameter R.rotated,Subtype.ext_iff,Subtype.ext_iff,Subtype.ext_iff,
    R.parameter_counter,R.parameter_rotated]

theorem tensor_iff (Q : Marking C) (z : Root) :
    IsTensorEquivalent ℂ C (TensorModel z) ↔ (Q.parameter : ℂ) = z ∨
      (Q.parameter : ℂ) = (z : ℂ) ^ 2 ∨ (Q.parameter : ℂ) = (z : ℂ) ^ 4 := by
  rw [Q.tensor_iff_parameter (tensorMarking z),parameter_tensorMarking]

theorem tensor (Q : Marking C) : IsTensorEquivalent ℂ C (TensorModel Q.parameter) :=
  (Q.tensor_iff _).mpr (.inl rfl)

theorem untwisted (Q : Marking C) [BraidedCategory C] : (Q.parameter : ℂ) = 1 := by
  have a := Q.presentation.basis.rSymbol_hexagon
  have b := Q.presentation.basis.rSymbolInv_hexagon
  rw [Q.presentation.assoc] at a b
  exact Symbols.untwisted Q.parameter.property a b Q.presentation.basis.isInverseBraiding

end Marking

theorem tensor_iff (z w : Root) :
    IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ (z : ℂ) = w ∨
      (z : ℂ) = (w : ℂ) ^ 2 ∨ (z : ℂ) = (w : ℂ) ^ 4 := by
  rw [(tensorMarking z).tensor_iff w,parameter_tensorMarking]

theorem nonbraidable (z : Root) (h : (z : ℂ) ≠ 1) : IsEmpty (BraidedCategory (TensorModel z)) :=
  ⟨fun _ => h (by simpa using (tensorMarking z).untwisted)⟩

end CatLib.RepD14
