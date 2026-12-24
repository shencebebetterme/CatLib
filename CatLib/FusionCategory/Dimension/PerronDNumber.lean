/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:51:59 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CodegreeRealization

/-! # The Frobenius–Perron dimension as a formal codegree -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open CategoryTheory MonoidalCategory GrothendieckRing InducedUnit
set_option backward.isDefEq.respectTransparency false
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category.{0} C] [FusionCategory k C]

omit [CharZero k] in
/-- The global Frobenius–Perron dimension is the codegree of the
one-dimensional Perron representation. -/
theorem perron_codegree [Fintype (SimpleClass C)] :
    Codegree.formal (multifusionBasis k C)
      ((algebraMap ℂ (Module.End ℂ ℂ)).comp (Complex.ofRealHom.comp (fusionFPCharacter k))) =
      (fusionGlobalFPDim (C := C) k : ℂ) := by
  have dual (i : SimpleClass C) : fusionFPDim k (fusionDualClass k i).rep = fusionFPDim k i.rep :=
    (fusionFPDim_iso k (@SimpleClass.repOfIso _ _ _ (i.repᘁ : C) (simple_rightDual k i.rep))).trans
      (fusionFPDim_dual_rep k i)
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  simp only [Codegree.formal, multifusionBasis_apply, multifusionBasis_dual,
    RingHom.comp_apply, fusionFPCharacter_of, dual, Algebra.algebraMap_eq_smul_one,
    map_smul, LinearMap.trace_one, Module.finrank_self, Nat.cast_one, smul_eq_mul,
    mul_one, div_one, Equiv.refl_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
    Complex.ofReal_mul, sq]

/-- Ostrik, Corollary 1.3 over any algebraically closed characteristic-zero
base in the universes of the number-field realization. -/
theorem globalFPDim_isDNumber : IsDNumber (fusionGlobalFPDim (C := C) k : ℂ) := by
  let := SimpleClass.fintype k C
  rw [← perron_codegree]
  apply complexCodegree_isDNumber k
  intro W _
  exact IsSimpleOrder.eq_bot_or_eq_top W

end CatLib.FusionCategory
