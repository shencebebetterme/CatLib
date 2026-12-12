import CatLib.Models.GradedVec.NonfactorizableCenter
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open CatLib CategoryTheory CatLib.FusionCenter CatLib.GradedVec
open CatLib.GradedVec.InfiniteDihedral

local notation "V" => GradedVec ℂ (DihedralGroup 0)
local instance : TensorCategory ℂ V := TensorCategory.ofExisting ℂ _
local instance : TensorCategory ℂ (Center V) := TensorCategory.center ℂ V

example : IsTensorCategory ℂ V ∧ ¬ FiniteAbelianCategory ℂ V :=
  ⟨inferInstance, not_finite ℂ⟩

example :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : TensorCategory ℂ P)
      (T : DeligneTensorProduct.{0,1} ℂ (Center V) (Center V) P),
      Nonempty T.tensor.obj.Monoidal ∧ ¬ IsFactorizable ℂ (Center V) T :=
  exists_nonfactorizable_center ℂ (by simp)

example {P : Type 1} [Category.{0} P] [Abelian P] [Linear ℂ P]
    (T : DeligneTensorProduct.{0,1} ℂ (Center V) (Center V) P) :
    ¬ IsFactorizable ℂ (Center V) T := not_factorizable ℂ (by simp) T

#print axioms centerLift_not_full
#print axioms TensorIdentityAut.centralUnit_transparent
#print axioms TensorIdentityAut.centralUnit_hom_zero
#print axioms TensorIdentityAut.centralUnit_id_ne_zero
#print axioms TensorIdentityAut.not_factorizable_center
#print axioms characterMap_of_support
#print axioms characterMap_tensor
#print axioms characterAut
#print axioms characterAut_line_ne
#print axioms centerFiberEquiv
#print axioms mem_support_of_conjugate
#print axioms finite_conjugates
#print axioms small_halfBraiding
#print axioms essentiallySmall_center
#print axioms GradedVec.essentiallySmall
#print axioms exists_deligne_center
#print axioms not_finite
#print axioms infinite_reflection_class
#print axioms sign_fixes_center
#print axioms sign_nontrivial
#print axioms not_factorizable
#print axioms exists_tensorDeligne
#print axioms exists_nonfactorizable_center
