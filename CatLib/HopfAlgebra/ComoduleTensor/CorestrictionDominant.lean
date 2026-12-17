/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:26:46 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Corestriction
public import CatLib.HopfAlgebra.Generation.Family

/-!
# Dominance of corestriction (EGNO Exercise 1.9.6)

A change of coalgebra maps each matrix coefficient to its image.
Taking the sum over all finite comodules recovers the range of the
coalgebra map, even for infinite-dimensional coalgebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule

open CategoryTheory WithConv finiteRational
open scoped ModuleCat TensorProduct
universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B] (f : A →ₗc[k] B)

local notation "EA" => WithConv.linearEquiv k (A →ₗ[k] k)
local notation "EB" => WithConv.linearEquiv k (B →ₗ[k] k)

/-- A functional acts after corestriction by its pullback. -/
theorem corestrictEquiv_smul (X : FiniteRightComodule k A)
    (b : WithConv (B →ₗ[k] k)) (x : ((corestrict f).obj X).obj) :
    corestrictEquiv f X (b • x) =
      toConv (b.ofConv.comp f.toLinearMap) • corestrictEquiv f X x := by
  rw [← contract_coact EA X]
  change contract X.obj b.ofConv (f.toLinearMap.lTensor X.obj
    (coact EA X (corestrictEquiv f X x))) =
    contract X.obj (b.ofConv.comp f.toLinearMap) (coact EA X (corestrictEquiv f X x))
  simp only [contract, LinearMap.comp_apply, LinearMap.lTensor_comp_apply]

/-- The matrix coefficient space of the corestricted comodule. -/
theorem coefficientSpace_corestrict (X : FiniteRightComodule k A) :
    coefficientSpace EB ((corestrict f).obj X) = (coefficientSpace EA X).map f.toLinearMap := by
  apply Subspace.dualAnnihilator_inj.mp
  ext b
  rw [Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
  change (coefficientSpace EB ((corestrict f).obj X) ≤ LinearMap.ker (EB (toConv b))) ↔
    (coefficientSpace EA X).map f.toLinearMap ≤ LinearMap.ker b
  rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp]
  change _ ↔ coefficientSpace EA X ≤ LinearMap.ker (EA (toConv (b.comp f.toLinearMap)))
  rw [← annihilates_iff, ← annihilates_iff, (corestrictEquiv f X).surjective.forall]
  exact forall_congr' fun x => by
    rw [← corestrictEquiv_smul f X (toConv b), EmbeddingLike.map_eq_zero_iff]

theorem iSup_coefficientSpace_corestrict :
    (⨆ X : FiniteRightComodule k A, coefficientSpace EB ((corestrict f).obj X)) =
      LinearMap.range f.toLinearMap := by
  simp_rw [coefficientSpace_corestrict]
  rw [← Submodule.map_iSup, iSup_coefficientSpace_eq_top k A, Submodule.map_top]

/-- EGNO 1.9.6. Use the subquotient definition of surjectivity from 1.8.3. -/
theorem dominant_corestrict_iff :
    IsDominant (corestrict f) ↔ Function.Surjective f := by
  rw [show Function.Surjective f ↔ LinearMap.range f.toLinearMap = ⊤ from
    LinearMap.range_eq_top.symm, ← iSup_coefficientSpace_corestrict]
  refine ⟨fun h => ?_, dominant_of_coefficients EB (corestrict f)⟩
  apply top_unique
  rw [← iSup_coefficientSpace_eq_top k B]
  refine iSup_le fun Y => ?_
  obtain ⟨X, hX⟩ := h Y
  exact le_iSup_of_le X (coefficientSpace_subquotient EB hX)

end CatLib.FiniteRightComodule
