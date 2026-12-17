/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:22:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Descent.TableBaseChange
public import CatLib.HopfAlgebra.Descent.SmallForm
public import CatLib.HopfAlgebra.Transport

/-! # Comparing tables through a basis model and a Hopf equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent
open Module Coalgebra HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {R k A H ι : Type*} [CommRing R] [Field k] [Algebra R k]

namespace BasisModel

section
variable {U X : Type*} [AddCommGroup U] [Module R U] [AddCommGroup X] [Module k X]
  [Module R X] [IsScalarTower R k X] (m : BasisModel R k ι U X)

theorem repr_incl (x : U) (i : ι) :
    algebraMap R k (m.source.repr x i) = m.target.repr (m.incl x) i := by
  have h : (Algebra.linearMap R k) ∘ₗ m.source.coord i =
      ((m.target.coord i).restrictScalars R) ∘ₗ m.incl := by
    classical
    apply m.source.ext
    intro j
    simp [m.basis_eq, Basis.coord_apply, Finsupp.single_apply]
  exact LinearMap.congr_fun h x

end

variable [Ring A] [HopfAlgebra R A] [Ring H] [HopfAlgebra k H]
    [Algebra R H] [IsScalarTower R k H] (m : BasisModel R k ι A H)

/-- Scalar extension of structure constants along an injective comparison. -/
theorem table_eq (unit : m.incl 1 = 1) (mul : ∀ x y, m.incl (x*y) = m.incl x * m.incl y)
    (he : ∀ x, algebraMap R k (counit (R := R) x) = counit (R := k) (m.incl x))
    (hd : ∀ x, (m.tensor m).incl (comul (R := R) x) = comul (R := k) (m.incl x)) :
    (BialgebraTable.ofBasis m.source).map (algebraMap R k) = BialgebraTable.ofBasis m.target := by
  apply BialgebraTable.ext
  · intro i
    exact (m.repr_incl 1 i).trans (congrArg (fun x => m.target.repr x i) unit)
  · intro i j l
    have h := m.repr_incl (m.source i * m.source j) l
    rw [mul, m.basis_eq, m.basis_eq] at h
    exact h
  · intro i
    exact (he _).trans (congrArg (counit (R := k)) (m.basis_eq i))
  · intro i j l
    have h := (m.tensor m).repr_incl (comul (R := R) (m.source i)) (j,l)
    rw [hd, m.basis_eq] at h
    exact h

end BasisModel

variable [Ring H] [HopfAlgebra k H]

section Over
variable [IsDomain R] [IsTorsionFree R k] [Algebra R H] [IsScalarTower R k H]
  {b : Basis ι k H} (d : DefinedOver R b)

theorem DefinedOver.table_eq :
    letI := d.hopf
    (BialgebraTable.ofBasis d.model.source).map (algebraMap R k) = BialgebraTable.ofBasis b := by
  let := d.hopf
  exact d.model.table_eq rfl (fun _ _ => rfl) d.counit_eq d.comul_eq

/-- The descended algebra recovers the original one after extending scalars. -/
theorem DefinedOver.baseChange_equiv [Fintype ι] :
    letI := d.hopf
    Nonempty ((k ⊗[R] d.algebra) ≃ₐc[k] H) := by
  classical
  let := d.hopf
  rw [← BialgebraTable.equivalent_iff (d.model.source.baseChange k) b,
    BialgebraTable.ofBasis_baseChange, d.table_eq]
  exact BialgebraTable.equivalent_of_equiv b b (BialgEquiv.refl _ _)

end Over

section Equiv
variable [Ring A] [HopfAlgebra k A] (b : Basis ι k A) (e : A ≃ₐc[k] H)

def equivModel : BasisModel k k ι A H where
  source := b
  target := b.map e.toLinearEquiv
  incl := e.toLinearEquiv.toLinearMap
  basis_eq _ := rfl

theorem table_map_equiv :
    BialgebraTable.ofBasis (b.map e.toLinearEquiv) = BialgebraTable.ofBasis b := by
  let m := equivModel b e
  have h (x : A ⊗[k] A) : (m.tensor m).incl x =
      TensorProduct.map e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap x := by
    induction x using TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ u v => simp only [map_add, u, v]
  have ht := m.table_eq (map_one e) (map_mul e)
    (fun x => (CoalgHomClass.counit_comp_apply e x).symm)
    (fun x => (h _).trans (CoalgHomClass.map_comp_comul_apply e x))
  exact ht.symm

theorem antipode_map_equiv (i j : ι) :
    (b.map e.toLinearEquiv).repr (antipode k ((b.map e.toLinearEquiv) i)) j =
      b.repr (antipode k (b i)) j := by
  change (b.map e.toLinearEquiv).repr (antipode k (e (b i))) j = _
  rw [antipode_bialgEquiv]
  exact ((equivModel b e).repr_incl _ j).symm

end Equiv
end CatLib.ScalarDescent
