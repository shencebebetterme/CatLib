/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:51:48 +08:00
-/
module

public import CatLib.QuantumTopology.RMatrix
public import CatLib.HopfAlgebra.Transport
public import CatLib.HopfAlgebra.Ribbon
import CatLib.HopfAlgebra.Ribbon.Laws

/-! # Ribbon elements and isomorphisms of quasitriangular Hopf algebras

The counit and square conditions in R860 follow from CatLib's four
fields. This comparison retains both the element and its inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open HopfAlgebra Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring A] [HopfAlgebra k A]
variable {q : QuasitriangularStructure k H} {p : QuasitriangularStructure k A}

theorem RibbonElement.isRibbonElement (r : q.RibbonElement) :
    Hopf.IsRibbonElement k q.R.val r.v.val := by
  refine q.universalRMatrix.isRibbonElement_of_antipode_eq r.v.isUnit
    (fun x => (r.central x).eq) ?_ r.antipode_eq
  change comul (R := k) r.v.val * (q.flipped * q.R).val = _
  rw [r.comul_eq, mul_assoc, Units.inv_mul, mul_one]

def ofIsRibbonElement (q : QuasitriangularStructure k H) {v : H}
    (h : Hopf.IsRibbonElement k q.R.val v) : q.RibbonElement where
  v := h.isUnit_ribbon.unit
  central := h.central
  antipode_eq := h.antipode_eq
  comul_eq := by
    change comul (R := k) v = (v ⊗ₜ[k] v) * _
    have e : comul (R := k) v * (q.flipped * q.R).val = v ⊗ₜ[k] v := h.comul_mul
    rw [← e, mul_assoc, Units.mul_inv, mul_one]

@[ext] theorem RibbonElement.ext_val {r s : q.RibbonElement} (h : r.v.val = s.v.val) : r = s := by
  cases r
  cases s
  congr
  exact Units.ext h

def ribbonEquiv (q : QuasitriangularStructure k H) :
    q.RibbonElement ≃ {v : H // Hopf.IsRibbonElement k q.R.val v} where
  toFun r := ⟨r.v.val, r.isRibbonElement⟩
  invFun v := q.ofIsRibbonElement v.2
  left_inv _ := RibbonElement.ext_val rfl
  right_inv _ := Subtype.ext rfl

/-- A Hopf equivalence taking one specified R-matrix to the other. -/
def MapsR (q : QuasitriangularStructure k H) (p : QuasitriangularStructure k A)
    (e : H ≃ₐc[k] A) : Prop :=
  TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val = p.R.val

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
