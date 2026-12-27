/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 06:57:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraObjects

/-! # Chosen sections of multiplication

A separability section can be kept as data, for example when defining
the idempotent that computes a relative tensor product. The proposition
`IsSeparableAlgebraObject` forgets this choice.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

/-- A bimodule section of the multiplication of an algebra object. -/
structure SeparabilitySection (A : C) [MonObj A] where
  /-- A right inverse to multiplication. -/
  sec : A ⟶ A ⊗ A
  /-- Both outer regular actions preserve the section. -/
  bimodule : IsBimoduleComultiplication sec
  /-- Multiplication retracts the section. -/
  sec_mul : sec ≫ μ[A] = 𝟙 A

/-- Choose a section when a construction needs one. -/
noncomputable def IsSeparableAlgebraObject.section_ (h : IsSeparableAlgebraObject A) :
    SeparabilitySection A :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

namespace SeparabilitySection
variable (Δ : SeparabilitySection A)

include Δ in
/-- Forget the choice of section. -/
theorem isSeparable : IsSeparableAlgebraObject A := ⟨Δ.sec, Δ.bimodule, Δ.sec_mul⟩

/-- Acting on the first factor of the separability element recovers the section. -/
theorem whiskerLeft_unit_sec :
    A ◁ η[A] ≫ A ◁ Δ.sec ≫ (α_ A A A).inv ≫ μ[A] ▷ A = (ρ_ A).hom ≫ Δ.sec := by
  rw [← Δ.bimodule.1, MonObj.mul_one_assoc]

/-- Acting on the second factor of the separability element recovers the section. -/
theorem unit_whiskerRight_sec :
    η[A] ▷ A ≫ Δ.sec ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = (λ_ A).hom ≫ Δ.sec := by
  rw [← Δ.bimodule.2, MonObj.one_mul_assoc]

end SeparabilitySection

/-- An invertible multiplication is automatically an isomorphism of bimodules. -/
theorem IsSeparableAlgebraObject.of_mul_inverse (s : A ⟶ A ⊗ A)
    (hm : μ[A] ≫ s = 𝟙 _) (hs : s ≫ μ[A] = 𝟙 _) : IsSeparableAlgebraObject A := by
  let : IsIso μ[A] := ⟨s, hm, hs⟩
  have h : (α_ A A A).inv ≫ μ[A] ▷ A = A ◁ μ[A] := by
    rw [← cancel_mono μ[A], Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  refine ⟨s, ⟨?_, ?_⟩, hs⟩
  · rw [hm, h, ← whiskerLeft_comp, hs, whiskerLeft_id]
  · rw [hm, ← h, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hs, id_whiskerRight]

end CatLib
