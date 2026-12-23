/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:07:43 +08:00
-/
module

public import CatLib.FusionCategory.Morita.RelativeEnd
public import CatLib.FusionCategory.Center.NondegenerateRepresentative

/-! # The algebra on the balanced tensor with the dual

Kong–Runkel, Lemma 4.2 and Proposition 4.10(i), in right-module notation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.MatrixEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : RightModules A} {H : C} (a : ModuleInternalHom C M M H)
local notation "J" => M.A
local notation "D" => (M.Aᘁ : C)
local notation "W" => M.A ⊗ (M.Aᘁ : C)

def relativeRep :
    letI := left k p (J)
    ModuleInternalHom C M M (tensorDual M M) := by
  let := left k p (J)
  exact a.ofIsoObj (comparison k h a)

theorem relative_proj :
    letI := left k p (J)
    proj h (relativeRep k h a) = tensorDualπ M M := by
  let := left k p (J)
  apply (cancel_mono (comparison k h a).hom).mp
  rw [comparison_π]
  apply a.homEquiv.injective
  change (relativeRep k h a).homEquiv (proj h (relativeRep k h a)) = a.homEquiv (proj h a)
  rw [proj,proj,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- Both the idempotent defining the relative product and the unit
and multiplication on its image are computed on the matrix object. -/
theorem formulas :
    letI := left k p (J)
    let b := relativeRep k h a
    let B := ModuleInternalHom.endAlgebra b
    inc b ≫ tensorDualπ M M = 𝟙 B.X ∧
    tensorDualπ M M ≫ inc b = lift h M ▷ (D) ≫ (α_ (J) A (D)).hom ≫ (J) ◁ dualActionMap M ∧
    η[B.X] = η_ J D ≫ tensorDualπ M M ∧
    μ[B.X] = (inc b ⊗ₘ inc b) ≫ contract M ≫ tensorDualπ M M ∧
    (Module.finrank k (𝟙_ C ⟶ B.X) = 1 ↔ Simple M) := by
  let := left k p (J)
  let b := relativeRep k h a
  dsimp only
  rw [← relative_proj k h a]
  exact ⟨split h b,projector k h b,identity_formula h b,product_formula h b,haploid_iff k h b⟩

end CatLib.FrobeniusPairing.MatrixEnd

namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory ModuleInternalHom FrobeniusPairing RightModules MatrixEnd
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)
  (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]
  (sp : p.IsSpherical) (M : RightModules A.X) (nz : (p.dim M.A).asHom ≠ 0)

include sp nz in
/-- Any choice of the single internal end, independently of the choices
at the other module objects, gives the same Morita conclusion. -/
theorem nondegenerate_of_rep {H : C} (b : ModuleInternalHom C M M H) :
    let B := endAlgebra b
    Simple ((toActionModules B B).obj (Bimod.regular B)) ∧
      Nondegenerate p B.X ∧ AlgebraMoritaEquivalent A B := by
  classical
  let := RightModules.linearModuleCategory ℂ A.X
  choose V r using fun Y : RightModules A.X => exists_rep (C := C) ℂ M Y
  let f (Y : RightModules A.X) : Σ X : C, ModuleInternalHom C M Y X := ⟨V Y,(r Y).some⟩
  let g := Function.update f M ⟨H,b⟩
  let Q (u : Σ X : C, ModuleInternalHom C M M X) : Prop :=
    let B := endAlgebra u.2
    Simple ((toActionModules B B).obj (Bimod.regular B)) ∧
      Nondegenerate p B.X ∧ AlgebraMoritaEquivalent A B
  exact cast (congrArg Q (show g M = ⟨H,b⟩ from Function.update_self ..))
    (show Q (g M) from nondegenerate_end p A sp M nz (fun Y => (g Y).2))

include sp nz in
theorem nondegenerate_relative (h : Nondegenerate p A.X)
    {H : C} (a : ModuleInternalHom C M M H) :
    letI := MatrixEnd.left ℂ p M.A
    let B := endAlgebra (relativeRep ℂ h a)
    Simple ((toActionModules B B).obj (Bimod.regular B)) ∧
      Nondegenerate p B.X ∧ AlgebraMoritaEquivalent A B :=
  nondegenerate_of_rep p A sp M nz _

end CatLib.Bimodule
