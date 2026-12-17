/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:33:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DrinfeldRegularModel
public import CatLib.HopfAlgebra.Quantum.RMonodromyAntipode

/-! # Drinfeld's grouplike element -/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra TensorProduct TensorLeg
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "S" => antipode k (A := H)
local notation "Q" => (flipUnit q.R * q.R)
local notation "U" => q.drinfeldUnit
local notation "V" => antipodeOfUnit (k := k) (U)

/-- A unit tensored with itself. -/
def tensorSquareUnit (a : Hˣ) : (H ⊗[k] H)ˣ where
  val := a.val ⊗ₜ[k] a.val
  inv := a.inv ⊗ₜ[k] a.inv
  val_inv := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  inv_val := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]

theorem delta_antipode_drinfeld_of_coproduct
    (hu : (Δ) (U).val = ((U).val ⊗ₜ[k] (U).val) * ((Q)⁻¹).val) : (Δ) (S (U).val) = ((Q)⁻¹).val * ((V).val ⊗ₜ[k] (V).val) := by
  change Coalgebra.comul (S (U).val) = _
  calc _ = flipAntipodes ((Δ) (U).val) := LinearMap.congr_fun comul_antipode_reverse _
       _ = _ := by
         rw [hu, flipAntipodes_mul,
           flipAntipodes_inverse (Q) (Q) q.flipAntipodes_monodromy]
         rfl

/-- The element g = u⁻¹ S(u) is grouplike, including its counit normalization. -/
theorem drinfeldG_groupLike_of_coproduct
    (hc : (Δ) (U).val = ((U).val ⊗ₜ[k] (U).val) * ((Q)⁻¹).val ∧
      (Δ) (U).val = ((Q)⁻¹).val * ((U).val ⊗ₜ[k] (U).val)) : IsGroupLikeElem k q.drinfeldG.val := by
  constructor
  · change Coalgebra.counit (R := k) ((U).inv * S (U).val) = 1
    rw [Bialgebra.counit_mul, counit_antipode, ← Bialgebra.counit_mul, (U).inv_val, Bialgebra.counit_one]
  · let f := Units.map (Δ).toMonoidHom
    have hu : f (U) = (Q)⁻¹ * tensorSquareUnit (k := k) (U) := Units.ext hc.2
    have hv : f (V) = (Q)⁻¹ * tensorSquareUnit (k := k) (V) := Units.ext (q.delta_antipode_drinfeld_of_coproduct hc.1)
    have hg : f q.drinfeldG = (tensorSquareUnit (k := k) (U))⁻¹ * tensorSquareUnit (k := k) (V) := by
      change f ((U)⁻¹ * (V)) = _
      rw [map_mul, map_inv, hu, hv]
      group
    refine (congrArg Units.val hg).trans ?_
    exact Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

theorem drinfeldG_groupLike_of_finiteDimensional [FiniteDimensional k H] : IsGroupLikeElem k q.drinfeldG.val :=
  q.drinfeldG_groupLike_of_coproduct q.delta_drinfeld_of_finiteDimensional

theorem drinfeldG_groupLike {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H) : IsGroupLikeElem k q.drinfeldG.val :=
  q.drinfeldG_groupLike_of_coproduct q.delta_drinfeld

end CatLib.QuasitriangularStructure
