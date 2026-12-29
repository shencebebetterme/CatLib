/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:03:42 +08:00
-/
module

public import CatLib.TemperleyLieb.TiltingObstruction
public import CatLib.TemperleyLieb.CompletionRigidity
public import CatLib.Models.SlTwo.PieriComparison

/-! # Strong monoidal comparisons with the tilting quotient

At positive level, agreement of the unoriented loop values determines
whether the Jones–Wenzl functors to the tilting quotient admit coherent
tensorators. Negating the principal parameter preserves its squared
order and reverses the sign of the fundamental quantum integer.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory QuantumSL2 SlTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {ℓ : ℕ} {q : ℂˣ}

/-- Changing the sign of the parameter preserves the admissible level. -/
theorem neg_principal_primitive (ℓ : ℕ) :
    IsPrimitiveRoot (((-Weyl.principal ℓ : ℂˣ) : ℂ)^2) (ℓ+2) := by
  rw [Units.val_neg,neg_sq]
  exact Weyl.principal_primitive ℓ

/-- The fundamental tilting loop agrees with the positive diagram loop
at the negative of the principal parameter. -/
theorem loopValue_neg_principal (ℓ : ℕ) :
    loopValue ℓ = -quantumInteger ℂ (-Weyl.principal ℓ) 2 := by
  rw [loopValue_eq_qint (Weyl.principal_primitive ℓ) (Weyl.principal_val ℓ)]
  simp only [quantumInteger,Units.val_neg,zpow_neg,zpow_ofNat,neg_sq,inv_neg]
  let q := (Weyl.principal ℓ : ℂ)
  rw [show -q - -q⁻¹ = -(q - q⁻¹) by ring,div_neg,neg_neg]

section

variable (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation] (pos : 0 < ℓ)

include pos

/-- For any linear functor matching the alcove labels, a strong monoidal
structure exists exactly when the two fundamental loops agree. -/
theorem completion_monoidal_iff (F : Completion ℓ ⥤ Tilting.Quotient q)
    [F.Additive] [F.Linear ℂ]
    (lines : ∀ a, Nonempty (F.obj ((jwGenerators ℓ).matrices.obj a) ≅ Weyl.simpleObject h a)) :
    Nonempty F.Monoidal ↔ loopValue ℓ = -quantumInteger ℂ q 2 := by
  let := completionFusionCategory pos
  let := Weyl.fusionCategory h pos
  let := completionPairing ℓ
  let := Weyl.fundamentalPairing h pos
  exact (completionPieri pos).monoidal_iff_loop (Weyl.pieri h pos)
    (completionPairing_loop ℓ) (Weyl.fundamentalPairing_loop h pos) F lines

/-- The criterion for the given equivalence of the additive completion. -/
theorem tiltingEquivalence_monoidal_iff :
    Nonempty (tiltingEquivalence h).functor.Monoidal ↔
      loopValue ℓ = -quantumInteger ℂ q 2 :=
  completion_monoidal_iff h pos _ fun a =>
    ⟨(tiltingRestriction h).app _ ≪≫ tiltingIso h a⟩

/-- The criterion already holds on the original Jones–Wenzl quotient. -/
theorem tiltingFunctor_monoidal_iff :
    Nonempty (tiltingFunctor h).Monoidal ↔ loopValue ℓ = -quantumInteger ℂ q 2 := by
  constructor
  · rintro ⟨m⟩
    exact loop_constraint_of_strand h pos _ (tiltingIso h ⟨1,by omega⟩)
  · exact fun t => tiltingFunctor_monoidal_of_equivalence h
      ((tiltingEquivalence_monoidal_iff h pos).mpr t)

/-- For positive diagram loops the two parameters are the negative
principal root and its inverse. -/
theorem tiltingEquivalence_monoidal_iff_parameter :
    Nonempty (tiltingEquivalence h).functor.Monoidal ↔
      q = -Weyl.principal ℓ ∨ q = (-Weyl.principal ℓ)⁻¹ := by
  rw [tiltingEquivalence_monoidal_iff h pos, loopValue_neg_principal, neg_inj, eq_comm,
    Weyl.quantumInteger_two_eq_iff h (neg_principal_primitive ℓ)]

theorem tiltingFunctor_monoidal_iff_parameter :
    Nonempty (tiltingFunctor h).Monoidal ↔
      q = -Weyl.principal ℓ ∨ q = (-Weyl.principal ℓ)⁻¹ := by
  rw [tiltingFunctor_monoidal_iff h pos, ← tiltingEquivalence_monoidal_iff h pos,
    tiltingEquivalence_monoidal_iff_parameter h pos]

end

/-- At the negative principal parameter both comparison functors are
strong monoidal, compatibly with the given restriction isomorphism. -/
theorem tilting_neg_principal (pos : 0 < ℓ) :
    let h := neg_principal_primitive ℓ
    letI := Weyl.tensorStable h
    ∃ (_ : (tiltingEquivalence h).functor.Monoidal) (_ : (tiltingFunctor h).Monoidal),
      (tiltingRestriction h).hom.IsMonoidal := by
  let h := neg_principal_primitive ℓ
  let := Weyl.tensorStable h
  obtain ⟨m⟩ := (tiltingEquivalence_monoidal_iff h pos).mpr (loopValue_neg_principal ℓ)
  exact ⟨m,tiltingRestriction_monoidal h⟩

end CatLib.TemperleyLieb
