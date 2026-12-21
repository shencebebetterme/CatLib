/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:51:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ReynoldsPairing
public import CatLib.TensorCategory.Module.ActionEnd.LoewyFiltration

/-! # Reynolds ideals via the Frobenius pairing -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable (k : Type v) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [IsAlgClosed k]
    (ex : IsExactModuleAction C M)
local notation "R" => RightExactLinearFunctor k M M
local notation "A" => action k C M
local notation "U" => right k C M

open TensorFunctor FrobeniusPairing MonObj
attribute [local instance] ProjectiveEvaluation.abelian

/-- The n-th Reynolds ideal, Definition 6.1, as a subspace of the center
of the finite abelian category. -/
def reynolds (n : ℕ) : Submodule k ((𝟙_ R) ⟶ (𝟙_ R)) :=
  vanishing k (Loewy.ideal k n) (𝟙_ R)

namespace Reynolds
local notation "J" => adj k C M
local notation "B" => Mon.X (inducedUnitAlgebra J)
variable (hi : IsIndecomposableModuleCategory k C M)

include ex hi in
theorem faithful_right : (U).Faithful :=
  faithful k J (hi.transitive k ex)

variable (b : ExactPairing (inducedUnitAlgebra (adj k C M)).X (inducedUnitAlgebra (adj k C M)).X)
    (t : (inducedUnitAlgebra (adj k C M)).X ⟶ 𝟙_ C)
    (ht : @ExactPairing.evaluation _ _ _ _ _ b = μ[(inducedUnitAlgebra (adj k C M)).X] ≫ t)

include ex hi ht in
theorem kernel_test {G : R} (q : 𝟙_ R ⟶ G) (z : 𝟙_ R ⟶ 𝟙_ R) :
    kernel.ι ((U).map q) ≫ form J k b z = 0 ↔ kernel.ι q ≫ z = 0 := by
  let := faithful_right k C M ex hi
  let := (J).isRightAdjoint
  rw [← annihilator J k b t ht (kernel.ι q),← kernelComparison_comp_ι,
    assoc,comp_eq_zero_iff_of_epi (kernelComparison q (U))]

/-- The Frobenius isomorphism carries the annihilator of the kernel of
any quotient of the identity functor to functions on that quotient. -/
def forQuotient (ex : IsExactModuleAction C M) (hi : IsIndecomposableModuleCategory k C M)
    (ht : @ExactPairing.evaluation _ _ _ _ _ b = μ[B] ≫ t)
    {G : R} (q : 𝟙_ R ⟶ G) [Epi q] :
    ((U).obj G ⟶ 𝟙_ C) ≃ₗ[k] vanishing k (kernel.ι q) (𝟙_ R) := by
  let := (ActionEnd.exact k C M ex J).2
  let e := form J k b
  let V := vanishing k (kernel.ι q) (𝟙_ R)
  let W := vanishing k (kernel.ι ((U).map q)) (𝟙_ C)
  have p : V.map e.toLinearMap = W := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [Submodule.mem_map]
    have h : e z ∈ W ↔ z ∈ V := kernel_test k C M ex hi b t ht q z
    rw [h]
    exact ⟨fun ⟨x,hx,hxz⟩ => e.injective hxz ▸ hx,fun hz => ⟨z,hz,rfl⟩⟩
  exact (quotientForms k ((U).map q) (𝟙_ C)).trans (e.ofSubmodules V W p).symm

/-- Theorem 6.4 in the regular-module formulation of the Frobenius condition. -/
def ofRegular (ex : IsExactModuleAction C M) (hi : IsIndecomposableModuleCategory k C M)
    (φ : RightModules.regular (B) ≅ RightModules.dualRegular (B)) (n : ℕ) :
    Loewy.functions k C M n ≃ₗ[k] reynolds k M n :=
  forQuotient k C M (regularPairing B φ.symm) (regularCounit B φ.symm) ex hi
    (regularPairing_eval B φ.symm) (quotient k (Loewy.stage k n))

end Reynolds
end CatLib.ActionEnd
