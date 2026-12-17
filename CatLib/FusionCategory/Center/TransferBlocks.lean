/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:33:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRepresentation
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The complexified Grothendieck ring as a product of matrix algebras

The central transfer representations act on the multiplicity spaces in
the induced unit. Their product is faithful since the simple transfers
form a basis of all endomorphisms of that object. The induction Gram
computes the dimension of the product and gives surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open scoped TensorProduct Classical
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C)
local notation "U" => centralInductionObj (C := C) ℂ (𝟙_ C)
local notation "G" => ℂ ⊗[ℤ] GrothendieckRing C
local notation "L" => SimpleClass (Center C)

/-- The representation on the multiplicity space, extended to complex scalars. -/
def complexTransfer (b : L) : G →ₐ[ℂ] Module.End ℂ (b.rep ⟶ U) :=
  AlgHom.liftEquiv ℤ ℂ _ _ (transferRepresentation p b.rep).toIntAlgHom

def transferLinear : G ≃ₗ[ℂ] (U ⟶ U) :=
  ((simpleBasis ℂ).baseChange ℂ).equiv (transferBasis p) (Equiv.refl _)

theorem complexTransfer_eq (b : L) (z : G) (v : b.rep ⟶ U) :
    complexTransfer p b z v = v ≫ transferLinear p z := by
  let B := (simpleBasis (C := C) ℂ).baseChange ℂ
  have step (i : SimpleClass C) :
      complexTransfer p b (B i) v = v ≫ transferLinear p (B i) := by
    have q : transferLinear p (B i) = transferEnd ℂ p i.rep := by
      simp only [transferLinear,B,Module.Basis.equiv_apply,Equiv.refl_apply,transferBasis_apply]
    rw [q]
    simp only [B,Module.Basis.baseChange_apply,simpleBasis_apply,complexTransfer,
      AlgHom.liftEquiv_tmul,one_smul]
    exact transferRepresentation_of p b.rep i.rep v
  rw [← B.sum_repr z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, step,
    Preadditive.comp_sum, Linear.comp_smul]

variable {ι : Type*} [Fintype ι] (e : ι ≃ SimpleClass (Center C))

def transferMatrix (i : ι) :
    Module.End ℂ ((e i).rep ⟶ U) ≃ₐ[ℂ]
      Matrix (Fin (Restriction.vacuum (C := C) (e i))) (Fin (Restriction.vacuum (C := C) (e i))) ℂ :=
  LinearMap.toMatrixAlgEquiv (Module.finBasisOfFinrankEq ℂ _ (vacuum_induction (C := C) (e i)))

/-- The block at label i has order the multiplicity of the tensor unit
in the restriction of simple i. Zero blocks can be retained. -/
def transferBlocks : G ≃ₐ[ℂ]
    ∀ i, Matrix (Fin (Restriction.vacuum (C := C) (e i))) (Fin (Restriction.vacuum (C := C) (e i))) ℂ := by
  let := Fintype.ofEquiv ι e
  let F : G →ₐ[ℂ] ∀ i, Matrix (Fin (Restriction.vacuum (C := C) (e i))) (Fin (Restriction.vacuum (C := C) (e i))) ℂ :=
    AlgHom.pi fun i => (transferMatrix e i).toAlgHom.comp (complexTransfer p (e i))
  have inj : Function.Injective F := by
    intro x y h
    apply (transferLinear p).injective
    apply hom_ext_from_simple ℂ
    intro b v
    obtain ⟨i,rfl⟩ := e.surjective b
    rw [← complexTransfer_eq, ← complexTransfer_eq]
    have q : complexTransfer p (e i) x = complexTransfer p (e i) y :=
      (transferMatrix e i).injective (congrFun h i)
    rw [q]
  have dim : Module.finrank ℂ G =
      Module.finrank ℂ (∀ i, Matrix (Fin (Restriction.vacuum (C := C) (e i))) (Fin (Restriction.vacuum (C := C) (e i))) ℂ) := by
    rw [Module.finrank_eq_card_basis ((simpleBasis (C := C) ℂ).baseChange ℂ)]
    simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Fintype.card_fin,Module.finrank_self,mul_one]
    exact (Nat.card_eq_fintype_card.symm.trans vacuum_norm.symm).trans
      (e.sum_comp (fun b => vacuum b * vacuum b)).symm
  let := Module.Finite.of_basis ((simpleBasis (C := C) ℂ).baseChange ℂ)
  refine AlgEquiv.ofBijective F ⟨inj,?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap)
    dim).mp inj

end CatLib.InducedUnit
