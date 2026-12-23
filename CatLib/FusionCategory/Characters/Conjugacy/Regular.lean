/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:20:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Characters.Ring
public import CatLib.CategoryTheory.Semisimple.EndRing
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # A regular eigenvector in the Grothendieck algebra in arbitrary characteristic -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
set_option quotPrecheck false
local notation "B" => (compositionBasis (C := C) k).baseChange k

/-- Multiplication by a basis element after extension of scalars. -/
theorem basis_mul (i j : SimpleClass C) :
    (B) i * (B) j = ∑ x : SimpleClass C, (fusionMatrix k i.rep x j : k) • (B) x := by
  simp only [Module.Basis.baseChange_apply,compositionBasis_apply,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,← of_tensor]
  rw [GrothendieckRing.of_eq_sum_simples k (i.rep ⊗ j.rep),TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [TensorProduct.tmul_smul]
  simp only [fusionMatrix,fusionMultiplicity,Nat.cast_smul_eq_nsmul]

/-- The left eigenvector has eigencharacter X ↦ dim(X*). -/
def regular : R := ∑ j : SimpleClass C, pivotalDimension k p j.rep • (B) j

theorem basis_mul_regular (i : SimpleClass C) :
    (B) i * regular k p = pivotalDimension k p (i.repᘁ : C) • regular k p := by
  unfold regular
  simp only [Finset.mul_sum,mul_smul_comm,basis_mul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_smul,← pivotalDimension_tensor,pivotalDimension_sum_simples]
  apply congrArg (· • (B) x)
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  have t := congrFun (congrFun (fusionMatrix_rightDual k i.rep) j) x
  exact congrArg (fun n : ℕ => (n : k) * pivotalDimension k p j.rep) t.symm

theorem regular_ne_zero : regular k p ≠ 0 := by
  intro h
  have e := congrArg ((B).coord (fusionUnitClass k)) h
  simp only [regular,map_sum,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,map_zero] at e
  have t := congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (pivotalDimension_iso p (fusionUnitClassRepIso k))
  exact one_ne_zero ((pivotalDimension_unit_over k p).symm.trans (t.symm.trans e))

theorem regular_square (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    regular k p * regular k p = categoricalDimOfIso k s • regular k p := by
  conv_lhs => lhs; unfold regular
  simp only [Finset.sum_mul,smul_mul_assoc,basis_mul_regular,smul_smul,
    categoricalDimOfIso_eq_pivotal_sum k p s,Finset.sum_smul]

include p in
theorem nonzero [IsSemisimpleRing (k ⊗[ℤ] GrothendieckRing C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    categoricalDimOfIso k s ≠ 0 := by
  intro zero
  have sq := regular_square k p s
  rw [zero,zero_smul] at sq
  have sandwich (y : k ⊗[ℤ] GrothendieckRing C) : regular k p * (y * regular k p) = 0 := by
    rw [← (B).sum_repr y,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_mul_assoc,basis_mul_regular,mul_smul_comm,mul_smul_comm,sq,smul_zero,smul_zero]
  let := Module.Finite.of_basis (B)
  let : IsArtinianRing (R) := isArtinian_of_tower k inferInstance
  apply regular_ne_zero k p
  apply Ideal.mem_bot.mp
  rw [← IsArtinianRing.isSemisimpleRing_iff_jacobson.mp (inferInstance : IsSemisimpleRing (R)),
    ← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  refine ⟨1 - y * regular k p,Ideal.mem_bot.mpr ?_⟩
  rw [mul_assoc,sub_mul,one_mul,mul_assoc,sandwich,mul_zero,sub_zero,add_sub_cancel,sub_self]

end CatLib.FusionCenter.CharacterTable
