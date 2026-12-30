/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:24 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.ReducedBasis
public import CatLib.FusionCategory.NearGroup.CoreForm

/-! # Transport of the reduced four-slot core -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
open scoped Kronecker
variable {D : Type} [DecidableEq G] [Fintype G] [Fintype D] [DecidableEq D]
  {coord : G × D ≃ M} (U : (Matrix D D ℂ)ˣ)

local notation "T" => S.reducedGauge coord U • R

/-- A four-slot coefficient of the core at a fixed character. -/
def coreMatrix (coord : G × D ≃ M) (a : G) : Matrix (D × D) (D × D) ℂ :=
  Matrix.of fun i j => S.reducedCore R coord a i.1 i.2 j.1 j.2

omit [DecidableEq G] [DecidableEq D] [Fintype G] [Fintype D] in
theorem reducedCore_ext {R Q : N.Recoupling ℂ} (h : ∀ a,
    S.coreMatrix R coord a = S.coreMatrix Q coord a) :
    S.reducedCore R coord = S.reducedCore Q coord := by
  funext a d e f p
  exact congrFun (congrFun (h a) (d,e)) (f,p)

omit [DecidableEq G] [DecidableEq D] [Fintype G] [Fintype D] in
theorem coreMatrix_apply (a : G) (d e f p : D) :
    S.coreMatrix R coord a (d,e) (f,p) = S.reducedCore R coord a d e f p := rfl

theorem reduced_core (a : G) :
    S.coreMatrix (T) coord a * (U.val ⊗ₖ U.val) =
      (U.val ⊗ₖ U.val) * S.coreMatrix R coord a := by
  ext ⟨d,e⟩ ⟨f,p⟩
  have w := congrFun (congrFun (S.basis_core R (expandUnit coord U))
    (coord (0,d),coord (0,e))) (coord (a,f),coord (0,p))
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply] at w ⊢
  have reindex (r : M → ℂ) : (∑ i, r i) = ∑ i : G, ∑ j : D, r (coord (i,j)) := by
    rw [← Equiv.sum_comp coord,Fintype.sum_prod_type]
  simp only [reindex,expandUnit,expand,Matrix.of_apply,Equiv.symm_apply_apply] at w
  simp only [ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true] at w
  exact w

end CatLib.FusionMultiplicity.NearGroup
