/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:14:18 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Criterion

/-! # Nikshych–Riepel, Proposition 5.2 for the two factors of G × Gᵒᵖ -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory
open MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open MonoidalLeftAction
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G]
attribute [local instance] FusionCategory.reverseTensor monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
local notation "V" => Untwisted k G

namespace TwoFactors
variable (G) in
abbrev left : G →* G × Gᵐᵒᵖ := MonoidHom.inl G Gᵐᵒᵖ

variable (G) in
def right : G →* G × Gᵐᵒᵖ :=
  MonoidHom.mk' (fun g => (1,MulOpposite.op g⁻¹)) (by
    intro x y
    exact Prod.ext (one_mul _).symm (congrArg MulOpposite.op (mul_inv_rev x y)))

theorem commute (x y : G) : left G x * right G y = right G y * left G x :=
  Prod.ext ((mul_one _).trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)

theorem left_injective : Function.Injective (left G) := fun _ _ h => congrArg Prod.fst h
theorem right_injective : Function.Injective (right G) :=
  fun _ _ h => inv_injective (congrArg (fun z : G × Gᵐᵒᵖ => z.2.unop) h)

scoped instance left_normal : (left G).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ g
  exact ⟨g.1*x*g.1⁻¹,Prod.ext rfl (by change 1 = g.2 * 1 * g.2⁻¹; simp)⟩

scoped instance right_normal : (right G).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ g
  let z := g * right G x * g⁻¹
  exact ⟨z.2.unop⁻¹,Prod.ext (by change 1 = g.1 * 1 * g.1⁻¹; simp)
    (by change MulOpposite.op (z.2.unop⁻¹)⁻¹ = z.2; rw [inv_inv]; rfl)⟩

variable [Finite G] [IsAlgClosed k]

/-- The opposite group remains finite in the standard two-factor construction. -/
scoped instance finite_mulOpposite {A : Type*} [Finite A] : Finite Aᵐᵒᵖ :=
  Finite.of_equiv A MulOpposite.opEquiv

variable (k G) in
def standard : Axes k (left G) (right G) := axes k _ _ commute

omit [Finite G] [IsAlgClosed k] in
theorem exists_axes : Nonempty (Axes k (left G) (right G)) :=
  axes_exist k _ _ commute

variable (P : SubgroupDatum (trivialTwist k (G × Gᵐᵒᵖ))) (A : Axes k (left G) (right G))
local notation "ModP" => RightModules P.alg.X

/-- Invertibility means existence of a second finite linear bimodule
and both universal relative products with the regular targets. -/
theorem invertible_iff [CharZero k] :
    letI := A.leftAction (ModP)
    letI := A.rightAction (ModP)
    letI := A.bimodule (ModP)
    (∃ (N : Type (u+1)) (_ : Category.{u} N) (_ : Abelian N) (_ : Linear k N)
       (_ : MonoidalLeftAction (V) N) (_ : MonoidalRightAction (V) N)
       (_ : BimoduleCategory (V) (V) N),
       FiniteAbelianCategory k N ∧ LinearModuleCategory (V) N k ∧
       LinearModuleCategory (V)ᴹᵒᵖ N k ∧
       Nonempty (InverseBimoduleCategories.{u,u+1} k (V) (V) (ModP) N)) ↔
      Bitransitive.Admissible P.H P.ψ (left G).range (right G).range := by
  let := A.leftAction (ModP)
  let := A.rightAction (ModP)
  let := A.bimodule (ModP)
  let : FiniteAbelianCategory k (ModP) := RightModules.finiteAbelian k P.alg
  let := P.linearModule
  let := A.leftLinear (ModP)
  let := A.rightLinear (ModP)
  refine (BimoduleCategory.dualTranslations_iff.{u+1,u} k (b := A.bimodule (ModP))).symm.trans ?_
  rw [P.dual_iff_admissible A left_injective right_injective commute]
  unfold Bitransitive.Admissible
  tauto

end TwoFactors
end CatLib.TwistedGradedVec
