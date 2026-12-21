/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:46:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Transparent
public import CatLib.TensorCategory.Module.ActionEnd.RegularReynolds

/-! # A central Frobenius functional for the modular Fourier transform -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open FusionCenter
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

/-- Invariance under the half-braiding of the adjoint algebra. -/
def Invariant (l : A ⟶ 𝟙_ C) : Prop :=
  ∀ X : C, ((Z).2.β X).hom ≫ X ◁ l = l ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv

variable {k C} [IsAlgClosed k] [BraidedCategory C]

theorem exists_invariant (nd : Nondegenerate k C) :
    ∃ l : obj k C ⟶ 𝟙_ C, Invariant k C l ∧ PerfectEvaluation (multiply k C ≫ l) := by
  let := RingCategory.simpleUnit (C := C) k
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  let h := regularExactModuleAction C
  have tr : TransitiveAction C C := FiniteFactorization.regular_transitive k
  let hi := tr.indecomposable k
  let u := Reynolds.dual_regular k C (unimodular nd) h hi
  obtain ⟨t,H⟩ := Reynolds.exists_central_form k C C h hi u
  let := centerRigid (C := C)
  obtain ⟨p,hp⟩ := H.pairing
  let q := mapExactPairing (Center.forget C) Z Z
  have e : q.evaluation' = multiply k C ≫ t.f := by
    change 𝟙 _ ≫ p.evaluation'.f ≫ 𝟙 _ = _
    rw [hp,id_comp,comp_id]
    exact congrArg (· ≫ t.f) (Reynolds.lift_mul k C C)
  refine ⟨t.f,fun X => ?_,e ▸ perfectEvaluation q⟩
  exact (t.comm X).symm

end CatLib.AdjointEnd

namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {k : Type v} [Field k] {C : Type*} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C]

/-- The Fourier transform compares the two right duals, one given by
the Frobenius pairing and the other by the monodromy copairing. -/
theorem fourier_iso (nd : Nondegenerate k C) {l : obj k C ⟶ 𝟙_ C}
    (h : PerfectEvaluation (multiply k C ≫ l)) : IsIso (fourier k C l) := by
  obtain ⟨p,hp⟩ := h.pairing
  obtain ⟨q,hq⟩ := nd
  have eq : (rightDualIso p q).hom = fourier k C l := by
    change (ρ_ _).inv ≫ _ ◁ q.coevaluation' ≫ _ ◁ (𝟙 _ ▷ _) ≫ (α_ _ _ _).inv ≫
      p.evaluation' ▷ _ ≫ (λ_ _).hom = _
    rw [id_whiskerRight,whiskerLeft_id,id_comp,hq,hp,comp_whiskerRight,assoc]
    rfl
  rw [← eq]
  infer_instance

end CatLib.AdjointEnd
