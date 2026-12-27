/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:50:57 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import CatLib.HopfAlgebra.Transport
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # The inverse convention for a ribbon element

With EGNO Definition 8.11.1 the balancing transformation acts by the
inverse of the ribbon element, as in the correction to Proposition 8.11.2.
-/

@[expose] public section
namespace CatLib.QuasitriangularStructure
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

private def diagonalUnit (u : Hˣ) : (H ⊗[k] H)ˣ where
  val := u.val ⊗ₜ[k] u.val
  inv := u.inv ⊗ₜ[k] u.inv
  val_inv := by rw [Algebra.TensorProduct.tmul_mul_tmul, u.val_inv, Algebra.TensorProduct.one_def]
  inv_val := by rw [Algebra.TensorProduct.tmul_mul_tmul, u.inv_val, Algebra.TensorProduct.one_def]

private theorem comul_inv (u : Hˣ) (central : ∀ h : H, Commute u.val h) (p : (H ⊗[k] H)ˣ)
    (coprod : comul (R := k) u.val = (u.val ⊗ₜ[k] u.val) * p.val) :
    comul (R := k) u.inv = (u.inv ⊗ₜ[k] u.inv) * p.inv := by
  have c (z : H ⊗[k] H) : Commute (u.val ⊗ₜ[k] u.val) z := by
    induction z with
    | add a b ha hb => exact ha.add_right hb
    | tmul a b =>
      unfold Commute SemiconjBy
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        (central a).eq, (central b).eq]
  have commute : Commute (diagonalUnit (k := k) u) p := Units.ext (c p.val).eq
  have eq : Units.map (Bialgebra.comulAlgHom k H).toMonoidHom u = diagonalUnit u * p := Units.ext coprod
  have inv := congrArg Inv.inv eq
  rw [mul_inv_rev, ← commute.inv_left.inv_right.eq] at inv
  exact congrArg Units.val inv

/-- The balancing law for the action of the inverse ribbon element. -/
theorem ribbon_comul_iff (q : QuasitriangularStructure k H) (v : Hˣ) (central : ∀ h, Commute v.val h) :
    comul (R := k) v.val = (v.val ⊗ₜ[k] v.val) * ((q.flipped * q.R)⁻¹).val ↔
      comul (R := k) v.inv = (v.inv ⊗ₜ[k] v.inv) * (q.flipped * q.R).val := by
  constructor
  · exact comul_inv v central (q.flipped * q.R)⁻¹
  · exact comul_inv v⁻¹ (fun h => (central h).units_inv_left) (q.flipped * q.R)

/-- Fixing a unit by the antipode is equivalent to fixing its inverse. -/
theorem antipode_inv_of_fixed (u : Hˣ) (h : antipode k u.val = u.val) :
    antipode k u.inv = u.inv := by
  have e := congrArg (antipode k) u.val_inv
  rw [antipode_mul_antidistrib, h, antipode_one] at e
  calc antipode k u.inv = (antipode k u.inv * u.val) * u.inv := by simp [mul_assoc]
       _ = u.inv := by rw [e, one_mul]

end CatLib.QuasitriangularStructure

/-! ## Transport under Hopf equivalences -/

noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring A] [HopfAlgebra k A]
variable {q : QuasitriangularStructure k H} {p : QuasitriangularStructure k A}

/-- A Hopf equivalence taking one specified R-matrix to the other. -/
def MapsR (q : QuasitriangularStructure k H) (p : QuasitriangularStructure k A)
    (e : H ≃ₐc[k] A) : Prop :=
  TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val = p.R.val

theorem MapsR.refl (q : QuasitriangularStructure k H) : MapsR q q (BialgEquiv.refl k H) := by
  change TensorProduct.map LinearMap.id LinearMap.id q.R.val = q.R.val
  rw [TensorProduct.map_id, LinearMap.id_apply]

theorem MapsR.symm {e : H ≃ₐc[k] A} (h : MapsR q p e) : MapsR p q e.symm := by
  unfold MapsR at *
  rw [← h, TensorProduct.map_map]
  have t : e.symm.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  rw [t, TensorProduct.map_id, LinearMap.id_apply]

theorem MapsR.trans {B : Type*} [Ring B] [HopfAlgebra k B]
    {s : QuasitriangularStructure k B} {e : H ≃ₐc[k] A} {f : A ≃ₐc[k] B}
    (h : MapsR q p e) (j : MapsR p s f) : MapsR q s (e.trans f) := by
  unfold MapsR at *
  change TensorProduct.map (f.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap)
    (f.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap) q.R.val = s.R.val
  rw [← TensorProduct.map_map, h, j]

/-- Transport ribbon elements along a quasitriangular equivalence. -/
def RibbonElement.map {e : H ≃ₐc[k] A} (h : MapsR q p e) (r : q.RibbonElement) :
    p.RibbonElement :=
  p.ofIsRibbonElement (v := e r.v.val) (by
    apply p.universalRMatrix.isRibbonElement_of_antipode_eq (r.v.isUnit.map e)
    · intro a
      obtain ⟨x, rfl⟩ := e.surjective a
      exact (r.central x).map e
    · let F := Algebra.TensorProduct.map e.toAlgEquiv.toAlgHom e.toAlgEquiv.toAlgHom
      have hΔ : F (comul (R := k) r.v.val) = comul (R := k) (e r.v.val) :=
        CoalgHomClass.map_comp_comul_apply e _
      have hσ : F (TensorProduct.comm k H H q.R.val) =
          TensorProduct.comm k A A p.R.val :=
        (TensorProduct.map_comm e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap _).trans
          (congrArg (TensorProduct.comm k A A) h)
      have hR : F q.R.val = p.R.val := h
      have t := congrArg F r.isRibbonElement.comul_mul
      rw [map_mul, map_mul, hΔ, hσ, hR] at t
      exact t
    · exact (antipode_bialgHom e.toBialgHom _).trans (congrArg e r.antipode_eq))

@[simp] theorem RibbonElement.map_val {e : H ≃ₐc[k] A} (h : MapsR q p e) (r : q.RibbonElement) :
    (r.map h).v.val = e r.v.val := rfl

def MapsR.ribbonEquiv {e : H ≃ₐc[k] A} (h : MapsR q p e) : q.RibbonElement ≃ p.RibbonElement where
  toFun := RibbonElement.map h
  invFun := RibbonElement.map h.symm
  left_inv r := RibbonElement.ext_val (e.symm_apply_apply r.v.val)
  right_inv r := RibbonElement.ext_val (e.apply_symm_apply r.v.val)

end CatLib.QuasitriangularStructure
