module

public import CatLib.TensorCategory.Module.CanonicalAlgebraCoordinates
public import CatLib.TensorCategory.Pivotal.Trace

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

/-- A map and its opposite mate satisfy both cap equations. -/
structure Compatible (P : Pairings X) (Q : Pairings Y) (f : X ⟶ Y)
    (g : Q.dual ⟶ P.dual) : Prop where
  forward : g ▷ X ≫ P.forward.evaluation' = Q.dual ◁ f ≫ Q.forward.evaluation'
  backward : f ▷ Q.dual ≫ Q.backward.evaluation' = X ◁ g ≫ P.backward.evaluation'

private theorem mate_cap (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) (g : Q.dual ⟶ P.dual)
    (h : g ▷ X ≫ P.forward.evaluation' = Q.dual ◁ f ≫ Q.forward.evaluation') :
    @rightAdjointMate C _ _ X Y P.right Q.right f = g := by
  let E := @tensorRightHomEquiv C _ _ Q.dual X P.dual (𝟙_ C) P.forward
  apply (cancel_mono (λ_ P.dual).inv).mp
  exact (@tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y P.right Q.right f).symm.trans
    ((congrArg E h.symm).trans
      (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X Q.dual P.right g))

/-- The two cap equations characterize morphisms of lifts to the double dual. -/
theorem compatible_iff [RightRigidCategory C] (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) :
    (∃ g, Compatible P Q f g) ↔
      f ≫ Q.liftIso.hom = P.liftIso.hom ≫ (doubleDual C).map f := by
  constructor
  · rintro ⟨g, h⟩
    exact P.liftIso_natural Q f g (mate_cap P Q f g h.forward)
      (mate_cap Q.swap P.swap g f h.backward)
  intro h
  let g := @rightAdjointMate C _ _ X Y P.right Q.right f
  refine ⟨g, @rightAdjointMate_comp_evaluation C _ _ X Y P.right Q.right f, ?_⟩
  have h₁ := rightMate_with_pairings (RightRigidCategory.rightDual X) P.right
    (RightRigidCategory.rightDual Y) Q.right f
  change fᘁ ≫ P.firstIso.hom = Q.firstIso.hom ≫ g at h₁
  have h₂ := rightMate_with_pairings Q.left (RightRigidCategory.rightDual Q.dual)
    P.left (RightRigidCategory.rightDual P.dual) g
  let t := @rightAdjointMate C _ _ Q.dual P.dual Q.left P.left g
  change t ≫ Q.secondIso.hom = P.secondIso.hom ≫ gᘁ at h₂
  have hh := congrArg rightAdjointMate h₁
  simp only [comp_rightAdjointMate] at hh
  have ht : t = f := by
    apply (cancel_mono Q.liftIso.hom).mp
    rw [h]
    change t ≫ Q.secondIso.hom ≫ Q.firstIso.homᘁ =
      (P.secondIso.hom ≫ P.firstIso.homᘁ) ≫ (fᘁ)ᘁ
    rw [← Category.assoc, h₂, Category.assoc, ← hh, ← Category.assoc]
  have he := @rightAdjointMate_comp_evaluation C _ _ Q.dual P.dual Q.left P.left g
  change t ▷ Q.dual ≫ Q.backward.evaluation' = X ◁ g ≫ P.backward.evaluation' at he
  rwa [ht] at he

theorem tensor_cap (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).forward.evaluation' =
      (α_ Q.dual P.dual (X ⊗ Y)).hom ≫ Q.dual ◁ (α_ P.dual X Y).inv ≫
      Q.dual ◁ (P.forward.evaluation' ▷ Y) ≫ Q.dual ◁ (λ_ Y).hom ≫ Q.forward.evaluation' := by
  change 𝟙 ((Q.dual ⊗ P.dual) ⊗ X ⊗ Y) ⊗≫ Q.dual ◁ (P.forward.evaluation' ▷ Y) ⊗≫
    Q.forward.evaluation' = _
  monoidal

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
