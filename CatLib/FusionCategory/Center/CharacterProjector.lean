/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterTransfer

public import CatLib.TensorCategory.Pivotal.PivotalIntegrality
public import CatLib.FusionCategory.Center.FormalCodegreeTrace

/-! # Formal codegree projectors for characters over the ground field -/

@[expose] public section
noncomputable section
namespace CatLib.CharacterProjector

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (χ : GrothendieckRing C →+* k)

/-- Pivotal dimension extends to a character on the Grothendieck ring. -/
def pivotalCharacterOver : GrothendieckRing C →+* k :=
  GrothendieckRing.lift (pivotalDimension k p)
    (fun e => congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (pivotalDimension_iso p e))
    (fun S hs => by
      rw [pivotalDimension_sum_simples k p S.X₂, pivotalDimension_sum_simples k p S.X₁,
        pivotalDimension_sum_simples k p S.X₃]
      simp only [fusion_hom_finrank_shortExact k _ S hs, Nat.cast_add, add_mul, Finset.sum_add_distrib])
    (pivotalDimension_tensor k p) (pivotalDimension_unit_over k p)

@[simp] theorem pivotalCharacterOver_of (X : C) :
    pivotalCharacterOver k p (GrothendieckRing.of X) = pivotalDimension k p X :=
  GrothendieckRing.lift_of ..

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ)

/-- Pivotal dimension extends to a character on the Grothendieck ring. -/
def pivotalCharacter : GrothendieckRing C →+* ℂ :=
  pivotalCharacterOver ℂ p

@[simp] theorem pivotalCharacter_of (X : C) :
    pivotalCharacter p (GrothendieckRing.of X) = pivotalDimension ℂ p X :=
  pivotalCharacterOver_of ℂ p X

section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C) (χ : GrothendieckRing C →+* k)

/-- The formal codegree of a one-dimensional character fixed by duality. -/
def codegree : k := ∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) ^ 2

/-- The one-dimensional formal codegree, with the dual on the second character value. -/
def dualCodegree : k :=
  ∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) * χ (GrothendieckRing.of (i.repᘁ : C))

theorem transferSum_square_dual : transferSum p χ ≫ transferSum p χ = dualCodegree χ • transferSum p χ := by
  conv_lhs => arg 2; unfold transferSum
  rw [Preadditive.comp_sum, dualCodegree]
  simp_rw [Linear.comp_smul, transferSum_comp_dual, smul_smul, Finset.sum_smul]

variable (hdual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep))

include hdual in
theorem transferSum_square : transferSum p χ ≫ transferSum p χ = codegree χ • transferSum p χ := by
  conv_lhs => arg 2; unfold transferSum
  rw [Preadditive.comp_sum, codegree]
  simp_rw [Linear.comp_smul, transferSum_comp p χ hdual, smul_smul, pow_two, Finset.sum_smul]

/-- The normalized transfer idempotent. -/
def projector : centralInductionObj k (𝟙_ C) ⟶ centralInductionObj k (𝟙_ C) :=
  (codegree χ)⁻¹ • transferSum p χ

include hdual in
theorem projector_idempotent (hn : codegree χ ≠ 0) : projector p χ ≫ projector p χ = projector p χ := by
  unfold projector
  rw [Linear.smul_comp, Linear.comp_smul, transferSum_square p χ hdual, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Sphericity identifies the dimension of the induced unit with
the sum of squared dimensions. -/
theorem induction_unit_sum_sq_over (k : Type*) [Field k] [IsAlgClosed k] {C : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical) : pivotalDimension k p (inductionEnd (𝟙_ C)) =
    ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  classical
  change pivotalDimension k p (⨁ fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ i.repᘁ) = _
  rw [pivotalDimension_biproduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [pivotalDimension_tensor, pivotalDimension_tensor, pivotalDimension_unit_over, mul_one, pow_two]
  exact congrArg (_ * ·) (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm)

/-- Pivotal trace of the transfer sum before normalization. -/
theorem transferSum_trace (hs : p.IsSpherical) :
    underlyingPivotalTrace k p (centralInductionObj k (𝟙_ C)) (transferSum p χ) =
      ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  classical
  let Z := centralInductionObj k (𝟙_ C)
  let t := underlyingPivotalTrace k p Z
  let u := fusionUnitClass (C := C) k
  have d1 : t (𝟙 Z) = ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
    change quantumDimension k ((𝟙 _) ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = _
    rw [Category.id_comp]
    exact induction_unit_sum_sq_over k p hs
  have traceSum : t (transferSum p χ) = ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
    unfold transferSum
    rw [map_sum, Finset.sum_eq_single u, map_smul, transferEnd_unit_rep_over k, d1]
    · have hu : χ (GrothendieckRing.of u.rep) = 1 := by
        rw [GrothendieckRing.of_iso (fusionUnitClassRepIso k), GrothendieckRing.of_unit, map_one]
      rw [hu, one_smul]
    · intro i _ hi
      rw [map_smul, show t (transferEnd k p i.rep) = 0 from transferEnd_trace_nonunit k p i hi, smul_zero]
    · simp
  exact traceSum

/-- The normalized character idempotent has pivotal trace equal to the
global dimension divided by its formal codegree. -/
theorem projector_trace (hs : p.IsSpherical) :
    underlyingPivotalTrace k p (centralInductionObj k (𝟙_ C)) (projector p χ) =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) / codegree χ := by
  rw [projector, map_smul, transferSum_trace p χ hs, smul_eq_mul, mul_comm, ← div_eq_mul_inv]

include hdual in
/-- The ratio of the spherical global dimension to this codegree is the
pivotal dimension of the image of the transfer idempotent. -/
theorem quotient_is_dimension (hs : p.IsSpherical) (hn : codegree χ ≠ 0) :
    ∃ Y : C, (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) / codegree χ =
      pivotalDimension k p Y := by
  let Z := centralInductionObj k (𝟙_ C)
  have idem := congrArg Center.Hom.f (projector_idempotent p χ hdual hn)
  obtain ⟨Y, it⟩ : ∃ Y : C, underlyingPivotalTrace k p Z (projector p χ) = pivotalDimension k p Y :=
    pivotalTrace_idempotent_eq_dimension k p _ idem
  exact ⟨Y, (projector_trace p χ hs).symm.trans it⟩

end

theorem induction_unit_sum_sq (hs : p.IsSpherical) : pivotalDimension ℂ p (inductionEnd (𝟙_ C)) =
    ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 :=
  induction_unit_sum_sq_over ℂ p hs

variable (hdual : ∀ i : SimpleClass C,
  χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep))

include hdual in
/-- Each formal codegree of a dual-invariant character belongs to every
subfield containing the spherical simple dimensions. -/
theorem codegree_mem (hs : p.IsSpherical) (hn : codegree χ ≠ 0)
    (K : Subfield ℂ) (hd : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep ∈ K) :
    codegree χ ∈ K := by
  obtain ⟨Y, eq⟩ := quotient_is_dimension p χ hdual hs hn
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  have nonzero : D ≠ 0 := by
    intro z
    have pos := inductionEnd_unit_dimension_pos p
    rw [induction_unit_sum_sq p hs] at pos
    change 0 < D.re at pos
    rw [z] at pos
    exact lt_irrefl 0 pos
  have result : codegree χ = D / pivotalDimension ℂ p Y := by rw [← eq]; change _ = D / (D / _); field_simp
  rw [result]
  apply K.div_mem (K.sum_mem fun i _ => K.pow_mem (hd i) 2)
  rw [pivotalDimension_sum_simples ℂ p Y]
  exact K.sum_mem fun i _ => K.mul_mem (natCast_mem K _) (hd i)

end CatLib.CharacterProjector

namespace CatLib.CharacterProjector
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- Formal-codegree divisibility for any character of the Grothendieck ring,
with the dual on the second factor to include nonreal characters. -/
theorem dual_quotient_is_dimension (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* k) (hn : dualCodegree χ ≠ 0) :
    ∃ X : C, (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) / dualCodegree χ =
      pivotalDimension k p X := by
  let Z := centralInductionObj k (𝟙_ C)
  let F : Z ⟶ Z := (dualCodegree χ)⁻¹ • transferSum p χ
  have idempotent : F ≫ F = F := by
    dsimp only [F]
    rw [Linear.smul_comp, Linear.comp_smul, transferSum_square_dual, smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨X,ht⟩ := pivotalTrace_idempotent_eq_dimension k p _ (congrArg Center.Hom.f idempotent)
  refine ⟨X, ?_⟩
  have tr : underlyingPivotalTrace k p Z F = (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) / dualCodegree χ := by
    dsimp only [F]
    rw [map_smul,transferSum_trace p χ hs,smul_eq_mul,mul_comm,←div_eq_mul_inv]
  exact tr.symm.trans ht

end CatLib.CharacterProjector
