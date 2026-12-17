/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:03:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates
public import CatLib.TensorCategory.Pivotal.Transport

/-! # Pivotal structures for the reversed tensor product

Two exact pairings describe a comparison with the double dual without
requiring either dual object to have been chosen by the rigid structure.
Reversing the tensor product interchanges the two cap equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

namespace PivotalTransport
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- Interchange the two pairings when reversing the tensor. -/
def reverse (P : Pairings X) : Pairings (mop X) where
  dual := mop P.dual
  forward := letI := P.backward; reverseExactPairing _ _
  backward := letI := P.forward; reverseExactPairing _ _

theorem reverse_natural [RigidCategory C] (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) (h : f ≫ Q.liftIso.hom = P.liftIso.hom ≫ (doubleDual C).map f) :
    f.mop ≫ (reverse Q).liftIso.hom =
      (reverse P).liftIso.hom ≫ (doubleDual Cᴹᵒᵖ).map f.mop := by
  obtain ⟨g, hg⟩ := (compatible_iff P Q f).mpr h
  exact (compatible_iff _ _ _).mp ⟨g.mop, Quiver.Hom.unmop_inj hg.backward.symm,
    Quiver.Hom.unmop_inj hg.forward.symm⟩

private theorem reverse_tensor_cap (P : Pairings X) (Q : Pairings Y) :
    ((reverse Q).tensor (reverse P)).forward.evaluation' =
      (reverse (P.tensor Q)).forward.evaluation' := by
  rw [tensor_cap]
  apply Quiver.Hom.unmop_inj
  change (α_ (X ⊗ Y) Q.dual P.dual).inv ≫ (α_ X Y Q.dual).hom ▷ P.dual ≫
    (X ◁ Q.backward.evaluation') ▷ P.dual ≫ (ρ_ X).hom ▷ P.dual ≫ P.backward.evaluation' =
    (Q.swap.tensor P.swap).forward.evaluation'
  rw [tensor_cap]
  dsimp only [Pairings.swap]
  monoidal

theorem reverse_tensor [RigidCategory C] (P : Pairings X) (Q : Pairings Y) :
    (reverse (P.tensor Q)).liftIso.hom =
      ((reverse Q).liftIso.hom ⊗ₘ (reverse P).liftIso.hom) ≫
        (doubleDualTensor (mop Y) (mop X)).hom := by
  have h : Compatible (reverse (P.tensor Q)) ((reverse Q).tensor (reverse P))
      (𝟙 _) (𝟙 _) := by
    constructor
    · simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
      exact (reverse_tensor_cap P Q).symm
    · simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp]
      exact reverse_tensor_cap Q.swap P.swap
  have e := (compatible_iff _ _ _).mp ⟨_, h⟩
  rw [Pairings.liftIso_tensor, Category.id_comp, (doubleDual Cᴹᵒᵖ).map_id, Category.comp_id] at e
  exact e.symm

def paired [RightRigidCategory C] (p : PivotalStructure C) (Z : C) : Pairings Z :=
  Pairings.ofLift (p.iso.app Z)

theorem paired_natural [RightRigidCategory C] (p : PivotalStructure C) (f : X ⟶ Y) :
    f ≫ (paired p Y).liftIso.hom = (paired p X).liftIso.hom ≫ (doubleDual C).map f := by
  simp only [paired, Pairings.liftIso_ofLift]
  exact p.iso.hom.naturality f

theorem paired_tensor [RightRigidCategory C] (p : PivotalStructure C) (X Y : C) :
    𝟙 (X ⊗ Y) ≫ ((paired p X).tensor (paired p Y)).liftIso.hom =
      (paired p (X ⊗ Y)).liftIso.hom ≫ (doubleDual C).map (𝟙 (X ⊗ Y)) := by
  rw [Category.id_comp, (doubleDual C).map_id, Category.comp_id]
  simp only [paired, Pairings.liftIso_tensor, Pairings.liftIso_ofLift]
  exact (p.tensor X Y).symm

end PivotalTransport
open PivotalTransport
variable {C : Type*} [Category* C]

/-- A pivot on the reversed tensor product, using the old dual and the two
pairings in exchanged order. -/
def reversePivotal [MonoidalCategory C] [RigidCategory C] (p : PivotalStructure C) :
    PivotalStructure Cᴹᵒᵖ where
  iso := NatIso.ofComponents (fun X => (reverse (paired p X.unmop)).liftIso)
    (fun f => reverse_natural _ _ _ (paired_natural p f.unmop))
  tensor X Y := by
    have h := reverse_natural _ _ _ (paired_tensor p Y.unmop X.unmop)
    change 𝟙 (X ⊗ Y) ≫ _ = _ ≫ (doubleDual Cᴹᵒᵖ).map (𝟙 (X ⊗ Y)) at h
    rw [Category.id_comp, (doubleDual Cᴹᵒᵖ).map_id, Category.comp_id, reverse_tensor] at h
    exact h.symm

attribute [local instance] FusionCategory.reverseTensor
variable (k : Type*) [Field k] [FusionCategory k C]

/-- The dimension in the reversed category is the original right trace. -/
theorem pivotalDimension_reverse (p : PivotalStructure C) (X : C) :
    pivotalDimension k (reversePivotal p) (mop X) = pivotalDimension k p (Xᘁ : C) := by
  change quantumDimension k (reverse (paired p X)).liftIso.hom = _
  rw [CanonicalAlgebra.pairings_trace]
  apply (pairingTrace_eq_iff k _ _ _).mpr
  apply Quiver.Hom.unmop_inj
  change rotationCup p X ≫ ε_ X (Xᘁ : C) =
    quantumDimension k (p.iso.hom.app (Xᘁ : C)) • 𝟙 (𝟙_ C)
  rw [← quantumDimension_asHom]
  have h := p.rightTrace_id X
  simpa only [PivotalStructure.rightTrace, PivotalStructure.dim, whiskerLeft_id,
    Category.id_comp] using h

theorem pivotalDimension_reverse_of_spherical (p : PivotalStructure C) (hs : p.IsSpherical)
    (X : C) : pivotalDimension k (reversePivotal p) (mop X) = pivotalDimension k p X := by
  rw [pivotalDimension_reverse]
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs X).symm

end CatLib.Frobenius
