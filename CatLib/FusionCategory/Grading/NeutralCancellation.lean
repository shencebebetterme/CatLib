/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:56:47 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.IdempotentFunctor
public import CatLib.FusionCategory.Grading.Corrected

/-! # Cancellation from dominance of the neutral products

Let `U` be the marked unit in `H₁`. The functors `U ⊗ -` and `- ⊗ U`
are idempotent up to isomorphism. Dominance of `H₁ × H_g → H_g` and
`H_g × H₁ → H_g` places every Schur generator in the retract closure
of each image. This yields cancellation before solving any pentagon.

For the role of cancellation in reconstructing unitors, see Kock,
*Elementary remarks on units in monoidal categories*.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.GradedStructure.NeutralTensor
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {H B : Type (u+1)}
  [Category.{u} H] [Preadditive H] [Linear k H] [Category.{u} B] [FusionCategory k B]
  {A : TensorReassociation H} {D : A.GradedStructure k G}
  (N : D.NeutralTensor B)

/-- Scalar endomorphisms give `𝟙 U ≠ 0` before extending the monoidal structure. -/
theorem unit_nonzero : 𝟙 N.unit ≠ 0 := by
  intro e
  apply one_ne_zero (α := k)
  apply N.unit_scalars.injective
  rw [map_one, map_zero]
  exact End.ext e

/-- For `X` neutral, `U ⊗ X ≅ X` follows from the marking. -/
def unitLeft (X : H) (h : D.grade X = 1) : A.tensor N.unit X ≅ X :=
  let e := (N.exhaustive X h).choose_spec.some
  (A.tensorLeft N.unit).mapIso e.symm ≪≫ N.μ _ _ ≪≫ N.base.mapIso (λ_ _) ≪≫ e

/-- For `X` neutral, `X ⊗ U ≅ X` follows from the marking. -/
def unitRight (X : H) (h : D.grade X = 1) : A.tensor X N.unit ≅ X :=
  let e := (N.exhaustive X h).choose_spec.some
  (A.tensorRight N.unit).mapIso e.symm ≪≫ N.μ _ _ ≪≫ N.base.mapIso (ρ_ _) ≪≫ e

/-- Products in `H₁ × H_g` belong to the image of `U ⊗ -`. -/
def unitLeftProduct (X Y : H) (h : D.grade X = 1) :
    A.tensor N.unit (A.tensor X Y) ≅ A.tensor X Y := by
  let := D.iso N.unit X Y
  exact (asIso (A.α N.unit X Y)).symm ≪≫ (A.tensorRight Y).mapIso (N.unitLeft X h)

/-- Products in `H_g × H₁` belong to the image of `- ⊗ U`. -/
def unitRightProduct (X Y : H) (h : D.grade Y = 1) :
    A.tensor (A.tensor X Y) N.unit ≅ A.tensor X Y := by
  let := D.iso X Y N.unit
  exact asIso (A.α X Y N.unit) ≪≫ (A.tensorLeft X).mapIso (N.unitRight Y h)

variable {I : Type*} (s : SchurGenerators k I H)

/-- If every generator splits off some `X ⊗ Y` with `X` neutral, then
`U ⊗ -` is fully faithful, even in the absence of a pentagon. -/
def cancelLeftOfDominance
    (dom : ∀ i, ∃ X Y, D.grade X = 1 ∧ Nonempty (Retract (s.obj i) (A.tensor X Y))) :
    (A.tensorLeft N.unit).FullyFaithful := by
  let : (A.tensorLeft N.unit).Additive := ⟨fun {_ _ f g} => D.map_add' _ f g⟩
  let : (A.tensorLeft N.unit).Linear k := ⟨fun f r => D.map_smul' r _ f⟩
  apply s.fullyFaithful_of_idempotent (A.tensorLeft N.unit)
    (fun _ h => D.tensor_nonzero N.unit_nonzero h)
    (fun X => ⟨N.unitLeftProduct N.unit X (N.neutral _)⟩)
  intro i
  obtain ⟨X,Y,h,⟨r⟩⟩ := dom i
  exact ⟨A.tensor X Y,⟨r.trans (Retract.ofIso (N.unitLeftProduct X Y h).symm)⟩⟩

/-- The corresponding criterion for full faithfulness of `- ⊗ U` uses
products `X ⊗ Y` with `Y` neutral. -/
def cancelRightOfDominance
    (dom : ∀ i, ∃ X Y, D.grade Y = 1 ∧ Nonempty (Retract (s.obj i) (A.tensor X Y))) :
    (A.tensorRight N.unit).FullyFaithful := by
  let : (A.tensorRight N.unit).Additive := ⟨fun {_ _ f g} => D.map_add f g _⟩
  let : (A.tensorRight N.unit).Linear k := ⟨fun f r => D.map_smul r f _⟩
  apply s.fullyFaithful_of_idempotent (A.tensorRight N.unit)
    (fun _ h => D.tensor_nonzero h N.unit_nonzero)
    (fun X => ⟨N.unitRightProduct X N.unit (N.neutral _)⟩)
  intro i
  obtain ⟨X,Y,h,⟨r⟩⟩ := dom i
  exact ⟨A.tensor X Y,⟨r.trans (Retract.ofIso (N.unitRightProduct X Y h).symm)⟩⟩

end CatLib.TensorReassociation.GradedStructure.NeutralTensor
