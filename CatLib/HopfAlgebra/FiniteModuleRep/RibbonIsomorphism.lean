/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:27:10 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRecovery
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Isomorphism classes of ribbon elements

In EGNO 8.11.2, fixing (H,R) leaves the automorphisms of H preserving R.
Bialgebra isomorphisms between Hopf algebras automatically preserve the
antipode. We take the quotient by this action on ribbon elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (q : QuasitriangularStructure k H)

/-- A bialgebra automorphism fixes the universal R-matrix. -/
def PreservesR (e : H ≃ₐc[k] H) : Prop :=
  TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val = q.R.val

variable {q}

theorem PreservesR.symm {e : H ≃ₐc[k] H} (h : q.PreservesR e) : q.PreservesR e.symm := by
  unfold PreservesR
  conv_lhs => rw [← show _ = q.R.val from h]
  rw [TensorProduct.map_map]
  have t : e.symm.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap = LinearMap.id :=
    LinearMap.ext e.symm_apply_apply
  rw [t, TensorProduct.map_id, LinearMap.id_apply]

theorem PreservesR.trans {e f : H ≃ₐc[k] H} (h : q.PreservesR e) (j : q.PreservesR f) :
    q.PreservesR (e.trans f) := by
  unfold PreservesR at *
  change TensorProduct.map (f.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap)
    (f.toAlgEquiv.toLinearMap ∘ₗ e.toAlgEquiv.toLinearMap) q.R.val = q.R.val
  rw [← TensorProduct.map_map, h, j]

variable (q)

/-- A quasitriangular Hopf automorphism carries the first ribbon element to the second. -/
def RibbonIsomorphic (r s : q.RibbonElement) : Prop :=
  ∃ e : H ≃ₐc[k] H, q.PreservesR e ∧ e r.v.val = s.v.val

theorem ribbonIsomorphic_equivalence : Equivalence q.RibbonIsomorphic where
  refl r := ⟨BialgEquiv.refl k H, by
    change TensorProduct.map LinearMap.id LinearMap.id q.R.val = q.R.val
    rw [TensorProduct.map_id, LinearMap.id_apply], rfl⟩
  symm := by
    rintro r s ⟨e, h, j⟩
    exact ⟨e.symm, h.symm, by rw [← j, e.symm_apply_apply]⟩
  trans := by
    rintro r s t ⟨e, h, j⟩ ⟨f, h', j'⟩
    exact ⟨e.trans f, h.trans h', (congrArg f j).trans j'⟩

def ribbonSetoid : Setoid q.RibbonElement :=
  ⟨q.RibbonIsomorphic, q.ribbonIsomorphic_equivalence⟩

/-- Ribbon elements modulo R-preserving Hopf algebra automorphisms. -/
abbrev RibbonClasses := Quotient q.ribbonSetoid

end CatLib.QuasitriangularStructure
