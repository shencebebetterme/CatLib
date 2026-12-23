/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:41:30 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.ClassTrace

/-! # Every column of the character table is a character of the Grothendieck algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)
variable [Fintype (SimpleClass C)]
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
variable (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)
variable (r : Conjugacy k I)
local notation "o" => fusionUnitClass (C := C) k

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
theorem basis_unit : (B) (o) = 1 := by
  rw [Module.Basis.baseChange_apply,GrothendieckRing.compositionBasis_apply,
    GrothendieckRing.of_iso (fusionUnitClassRepIso k),GrothendieckRing.of_unit]
  rfl

theorem unit_product (i j : SimpleClass C) :
    (B).repr ((B) i * (B) j) (o) = if (D) i = j then 1 else 0 := by
  simp only [basis_mul,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have t := fusionMultiplicity_unit k i j
  rw [show (D) i = j ↔ i = (D) j from ⟨fun e => by rw [← e,dual_dual],
    fun e => by rw [e,dual_dual]⟩]
  change (fusionMultiplicity k i.rep j.rep (o).rep : k) = _
  rw [← Int.cast_natCast,t,apply_ite (Int.cast : ℤ → k),Int.cast_one,Int.cast_zero]

theorem vacuum (i : SimpleClass C) (x : R) :
    (B).repr ((B) i * x) (o) = (B).repr x ((D) i) := by
  conv_lhs => rw [← (B).sum_repr x]
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,unit_product,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem component_ne : component k a p n r ≠ 0 := by
  intro e
  have t := coeff_unit k a p n r
  rw [e,map_zero,Finsupp.zero_apply,zero_mul] at t
  exact size_ne k p n r t.symm

variable [IsMulCommutative (k ⊗[ℤ] GrothendieckRing C)]

omit [Fintype (SimpleClass C)] in
include a p n in
theorem multiple (g : r.val.rep ⟶ (U)) : ∃ c : k, c • inclusion k r = g := by
  have u := (multiplicity_free k a p _ n).mpr inferInstance r.val
  have t := u.antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,inclusion_ne k r⟩)
  exact (finrank_eq_one_iff_of_nonzero' _ (inclusion_ne k r)).mp t g

omit [Fintype (SimpleClass C)] in
theorem exists_scalar (x : R) :
    ∃ c : k, x * component k a p n r = c • component k a p n r := by
  obtain ⟨c,e⟩ := multiple k a p n r (inclusion k r ≫ (equivalence k a p x).asHom)
  refine ⟨c,(equivalence k a p).injective ?_⟩
  rw [map_mul,map_smul,component,AlgEquiv.apply_symm_apply]
  apply End.ext
  change (retraction k p n r ≫ inclusion k r) ≫ _ = c • (retraction k p n r ≫ inclusion k r)
  rw [assoc,← e,Linear.comp_smul]

def evaluation : (R) →ₐ[k] k := by
  let c (x : R) := (exists_scalar k a p n r x).choose
  let y := component k a p n r
  have t (x : R) : x * y = c x • y := (exists_scalar k a p n r x).choose_spec
  have h {b d : k} : b • y = d • y → b = d :=
    fun e => smul_left_injective k (show y ≠ 0 from component_ne k a p n r) e
  refine { toFun := c
           map_zero' := h (by rw [← t,zero_mul,zero_smul])
           map_one' := h (by rw [← t,one_mul,one_smul])
           map_add' := fun x z => h (by rw [← t,add_mul,t x,t z,add_smul])
           map_mul' := fun x z => h ?_
           commutes' := fun z => h ?_ }
  · rw [← t,mul_assoc,t z,mul_smul_comm,t x,smul_smul,mul_comm (c z)]
  · rw [← t,← Algebra.smul_def,Algebra.algebraMap_self_apply]

theorem evaluate_mul (x : R) :
    x * component k a p n r = evaluation k a p n r x • component k a p n r :=
  (exists_scalar k a p n r x).choose_spec

theorem evaluate_basis (i : SimpleClass C) :
    evaluation k a p n r ((B) i) = entry k a p n r i := by
  have e := congrArg (fun x => (B).repr x (o)) (evaluate_mul k a p n r ((B) i))
  rw [vacuum,map_smul,Finsupp.smul_apply,smul_eq_mul] at e
  rw [entry_eq,e]
  have t := coeff_unit k a p n r
  rw [mul_comm] at t
  rw [mul_assoc,mul_left_comm (G),t,mul_left_comm,inv_mul_cancel₀ (size_ne k p n r),mul_one]

/-- Shimizu 6.10. -/
theorem first_row : entry k a p n r (o) = 1 := by
  rw [← evaluate_basis,basis_unit,map_one]

end CatLib.FusionCenter.CharacterTable
