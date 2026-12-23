/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:13:51 +08:00
-/
module

public import CatLib.FusionCategory.Morita.LeftEndSimple
public import CatLib.FusionCategory.Morita.LeftEndFormula

/-! # The end algebra of a left module on its balanced tensor with its dual -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.LeftEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : C} [ModObj A M]
local notation "R" => dualOfLeft A M
local notation "J" => (Mᘁ : C)
local notation "D" => ((Mᘁ : C)ᘁ : C)
local notation "μM" => ModObj.smul (M := A) (X := M)
variable {H : C} (a : ModuleInternalHom C (dualOfLeft A M) (dualOfLeft A M) H)
set_option quotPrecheck false
local notation "T" => relativeTensor (R).action (N := M)
local notation "πM" => relativeTensor.π (R).action (N := M)

variable (M)

/-- The coequalizer M* ⊗_A M represents endomorphisms of the dual right module. -/
def representation : ModuleInternalHom C (R) (R) (T) := by
  let := RightModules.linearModuleCategory k A
  exact rep k h (ModuleInternalHom.exists_rep (C := C) k (R) (R)).choose_spec.some

theorem quotient : project k h (representation k h M) = πM := by
  let := RightModules.linearModuleCategory k A
  exact projection k h (ModuleInternalHom.exists_rep (C := C) k (R) (R)).choose_spec.some

def algebra : Mon C := ModuleInternalHom.endAlgebra (representation k h M)

/-- Kong–Runkel, Lemma 4.2. The section and quotient split (2.4),
and multiplication contracts the middle pair with the pivotal cap. -/
theorem formulas :
    let B := algebra k h M
    let i := embed k (representation k h M) p
    i ≫ πM = 𝟙 (T) ∧
    πM ≫ i = lift h (R) ▷ M ≫ (α_ (J) A M).hom ≫ (J) ◁ μM ∧
    η[B.X] = rotationCup p M ≫ πM ∧
    μ[B.X] = (i ⊗ₘ i) ≫ contract k M p ≫ πM ∧
    (Module.finrank k (𝟙_ C ⟶ B.X) = 1 ↔ Simple (LeftActionModules.ofAction (A := A) M)) := by
  let b := representation k h M
  dsimp only
  rw [← quotient k h M]
  refine ⟨split k h b,projector k h b,?_,?_,
    (MatrixEnd.haploid_iff k h b).trans (simple_iff k h).symm⟩
  · rw [← unit k b,Category.assoc,split,Category.comp_id]
    rfl
  · rw [← Category.assoc,← mul k b,Category.assoc,split,Category.comp_id]
    rfl

end CatLib.FrobeniusPairing.LeftEnd

namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory FrobeniusPairing RightModules
set_option backward.isDefEq.respectTransparency false

/-- Kong–Runkel, Proposition 4.10(i), for the original left module and
the algebra on M* ⊗_A M. No choice of internal Hom is an input. -/
theorem left_representative {C : Type*} [Category* C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (sp : p.IsSpherical)
    (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]
    (nd : Nondegenerate p A.X) (M : C) [ModObj A.X M] (nz : (p.dim M).asHom ≠ 0) :
    let B := LeftEnd.algebra ℂ nd M
    Simple ((toActionModules B B).obj (Bimod.regular B)) ∧
      Nondegenerate p B.X ∧ AlgebraMoritaEquivalent A B := by
  have w : (p.dim (Mᘁ : C)).asHom ≠ 0 := by rwa [← sp M]
  exact nondegenerate_of_rep p A sp (dualOfLeft A.X M) w (LeftEnd.representation ℂ nd M)

end CatLib.Bimodule
