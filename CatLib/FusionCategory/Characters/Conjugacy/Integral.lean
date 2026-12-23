/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:49:35 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Cointegral
public import CatLib.FusionCategory.Integrals.ModularLaws

/-! # The integral is the projection onto the trivial simple -/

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
local notation "o" => fusionUnitClass (C := C) k
open CharacterProjector Integrals
local notation "η₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
local notation "μ₀" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))

theorem counit_element (v : SimpleClass C → k) :
    elements k a p v ≫ (ε₀) = v (o) • 𝟙 (𝟙_ C) := by
  have e := elements_pair k a p v (o)
  have t : internalCharacter k a p (o).rep = (ε₀) := by
    rw [internalCharacter,transfer_iso p (fusionUnitClassRepIso k),transfer_unit_general]
  have b : pivotalDimension k p (o).rep = 1 := by
    change d k p (o) = 1
    rw [← dimension_basis,basis_unit,map_one]
  apply (scalar k).injective
  rw [scalar_smul]
  rwa [t,b,mul_one] at e

theorem projector_counit : projector k a p (o) ≫ (ε₀) = 𝟙 _ := by
  rw [projector,counit_element,Pi.single_eq_same,one_smul]

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
theorem right_unit_action : rightAction a (𝟙_ C) = (μ₀) := by
  have t := right_map a (𝟙 (𝟙_ C))
  rw [I.map_id,Center.id_f,comp_id,id_whiskerRight,id_comp] at t
  exact t

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
theorem left_unit_action : leftAction a (𝟙_ C) = (μ₀) := by
  have t := left_map a (𝟙 (𝟙_ C))
  rw [I.map_id,Center.id_f,comp_id,whiskerLeft_id,id_comp] at t
  exact t

theorem right_supported (v : SimpleClass C → k)
    (h : RightInvariant (μ₀) (ε₀) (elements k a p v)) :
    v (o) • projector k a p (o) = elements k a p v := by
  have t : v * Pi.single (o) 1 = v (o) • Pi.single (o) 1 := by
    funext i
    by_cases e : i = (o)
    · simp [e]
    · simp [Pi.single_eq_of_ne e]
  rw [projector,← map_smul,← t,← elements_mul]
  change projector k a p (o) ≫ (λ_ (A)).inv ≫ elements k a p v ▷ (A) ≫ (μ₀) = _
  unfold RightInvariant at h
  erw [h,leftUnitor_inv_naturality_assoc,← whiskerLeft_comp_assoc,projector_counit,
    whiskerLeft_id,id_comp,← unitors_equal,Iso.inv_hom_id_assoc]

/-- Shimizu 6.1. Both invariance identities hold for the actual multiplication
of the adjoint algebra, before dividing by any categorical dimension. -/
theorem integral :
    LeftInvariant (μ₀) (ε₀) (projector k a p (o)) ∧
    RightInvariant (μ₀) (ε₀) (projector k a p (o)) := by
  let := FusionCategory.simpleUnit (C := C) k
  have d₀ : IsDistinguishedObject (𝟙_ C) := FusionCategory.isUnimodular k
  obtain ⟨l,n⟩ := exists_nonzero k a d₀
  obtain ⟨x,⟨hx,e⟩,_⟩ := right_integrals k a d₀ l n (𝟙 (𝟙_ C))
  obtain ⟨v,rfl⟩ := (elements k a p).surjective x
  have t := right_supported k a p v (by rw [← right_unit_action]; exact hx)
  have z : v (o) ≠ 0 := by
    intro y
    rw [← t,y,zero_smul,zero_comp] at e
    exact id_nonzero _ e.symm
  have r : projector k a p (o) ∈ right k a (𝟙_ C) := by
    have q := (right k a (𝟙_ C)).smul_mem (v (o))⁻¹
      (show elements k a p v ∈ right k a (𝟙_ C) from hx)
    rwa [← t,inv_smul_smul₀ z] at q
  have s : projector k a p (o) ∈ Integrals.left k a (𝟙_ C) := by
    rw [(left_eq_right_iff k a d₀).mpr ⟨Iso.refl _⟩]
    exact r
  exact ⟨by rw [← left_unit_action]; exact s,by rw [← right_unit_action]; exact r⟩

end CatLib.FusionCenter.CharacterTable
