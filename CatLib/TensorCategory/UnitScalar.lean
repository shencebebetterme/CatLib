/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms
public import CatLib.TensorCategory.Existence

/-! # Scalars on tensor units and simple objects -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
universe w v u

section Tensor
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [IsTensorCategory k C]

instance hasScalarEnd_unit : HasScalarEnd k (𝟙_ C) :=
  HasScalarEnd.of_bijective (IsTensorCategory.unit_scalars (k := k))

/-- Scalar extraction on the tensor unit is inverse to the unit algebra equivalence. -/
theorem TensorCategory.endScalar_eq_unitEndEquiv (f : End (𝟙_ C)) :
    endScalar k f.asHom = (TensorCategory.unitEndEquiv C k).symm f := by
  rw [eq_comm, AlgEquiv.symm_apply_eq]
  exact End.ext (HasScalarEnd.smul_id f.asHom).symm

end Tensor

namespace TensorCategory
section Schur

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- **Schur's lemma**: in a linear category with kernels over an algebraically closed field,
the endomorphism ring of a simple object with finite-dimensional endomorphisms is the ground
field. -/
theorem bijective_algebraMap_end_of_simple [HasKernels C] (X : C) [Simple X]
    [FiniteDimensional k (X ⟶ X)] : Function.Bijective (algebraMap k (End X)) := by
  constructor
  · intro a b h
    replace h := congrArg End.asHom h
    rw [algebraMap_end_apply, algebraMap_end_apply] at h
    exact smul_left_injective k (id_nonzero X) h
  · intro f
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f.asHom
    exact ⟨c, by apply End.ext; rw [algebraMap_end_apply]; exact hc⟩

/-- In a locally finite linear category over an algebraically closed field, the endomorphism
ring of a simple object is the ground field. -/
theorem _root_.CatLib.AdmitsLocallyFinite.bijective_algebraMap_end [AdmitsLocallyFinite k C] (X : C) [Simple X] :
    Function.Bijective (algebraMap k (End X)) := by
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsLocallyFinite.finite_hom (k := k) X X
  exact bijective_algebraMap_end_of_simple k X

end Schur

end TensorCategory

instance hasScalarEnd_simple (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [LocallyFinite k C] (X : C) [Simple X] : HasScalarEnd k X := by
  have := AdmitsLocallyFinite.ofExisting (C := C) k
  exact HasScalarEnd.of_bijective (AdmitsLocallyFinite.bijective_algebraMap_end k X)

end CatLib
