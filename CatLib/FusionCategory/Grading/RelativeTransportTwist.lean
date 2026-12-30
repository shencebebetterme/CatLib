/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected proofs adapted for CatLib from quantum-topology cc485809,
GCentre/Ribbon, GCentre/PivotalAction and GCrossed/TwistDual.
-/
module

public import CatLib.FusionCategory.Grading.RelativeTransportPivotal
public import CatLib.FusionCategory.Grading.RelativeKink

/-! # The crossed twist of a graded center in arbitrary rank -/

@[expose] public section
noncomputable section
namespace CatLib.SemisimpleGrading
open CategoryTheory MonoidalCategory Anchor
attribute [local instance] neutralMonoidal relativeRigid relativeIsTensor ChosenPivotal.leftDualPairing
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {k : Type*} [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] {γ : SemisimpleGrading k C G}
local notation "ss" => SemisimpleMultitensorCategory.semisimple (k := k) (C := C)
local notation "R" => RelativeCenter (ObjectProperty.ι (component k γ 1))

namespace Crossing

variable (a : ∀ g, Anchor k γ g)

/-- Evaluation of the action comparison for a cancelling pair of degrees. -/
def invComp (g : G) (P : R) : (family a g⁻¹).obj ((family a g).obj P) ⟶ P :=
  (compObjIso a g⁻¹ g P).hom ≫
    eqToHom (congrArg (fun m => (chosen a m P).pt) (inv_mul_cancel g)) ≫
      (oneIso a).hom.app P

/-- A morphism from a tensor product of crossed objects to the unit that is a morphism of the
action, whiskered with an object of the degree of the action. -/
theorem map_comp_unit_whiskerRight (g : G) (W : C) (hW : component k γ g W) (P Q : R)
    (f : P ⊗ Q ⟶ 𝟙_ R) :
    ((μIso a g P Q).hom ≫ (family a g).map f ≫ (εIso a g).inv).f ▷ W =
      (tensorE ((chosen a g P).e W hW) ((chosen a g Q).e W hW)).inv ≫ W ◁ f.f ≫ (unitE W).hom := by
  have h := (isOver_μIso a g P Q).comp ((isOver_map a g f).comp
    (isOver_inv (isOver_εIso a g)))
  simp only [Category.comp_id, Category.id_comp] at h
  exact (Iso.eq_inv_comp _).2 (h W hW)

include a in
/-- A crossed morphism past `Y ⊗ X` followed by the naturality of a half-braiding. -/
theorem comp_hexagon_aux {X Y Q : C} (V : R)
    (hU : component k γ 1 (Y ⊗ X)) (e : X ⊗ V.1 ≅ Y ⊗ X) (c : Y ⊗ Y ⟶ Q ⊗ Y) (κ : Q ⟶ V.1)
    (E : Y ⊗ X ⟶ 𝟙_ C)
    (h : ((α_ Y X V.1).hom ≫ Y ◁ e.hom ≫ (α_ Y Y X).inv ≫ c ▷ X ≫ (α_ Q Y X).hom) ≫
      κ ▷ (Y ⊗ X) = (swap V (Y ⊗ X) hU).inv) :
    (c ≫ κ ▷ Y) ▷ X ≫ (α_ V.1 Y X).hom ≫ V.1 ◁ E ≫ (ρ_ V.1).hom =
      (α_ Y Y X).hom ≫ Y ◁ e.inv ≫ (α_ Y X V.1).inv ≫ E ▷ V.1 ≫ (λ_ V.1).hom := by
  have hn : (swap V (Y ⊗ X) hU).inv ≫ V.1 ◁ E = E ▷ V.1 ≫ (λ_ V.1).hom ≫ (ρ_ V.1).inv := by
    have hu : component k γ 1 (𝟙_ C) := (component k γ 1).prop_unit
    have he : (swap V _ hu).inv = (λ_ V.1).hom ≫ (ρ_ V.1).inv :=
      ((isOver_oneIso a V _ hu).trans (whiskerLeft_id_f_comp _ V _)).symm.trans
        (congrArg RelativeCenter.Hom.f (unit_left a V))
    rw [← he, swap_inv_natural V hU hu E]
  have h' : (c ≫ κ ▷ Y) ▷ X ≫ (α_ V.1 Y X).hom =
      (α_ Y Y X).hom ≫ Y ◁ e.inv ≫ (α_ Y X V.1).inv ≫ (swap V (Y ⊗ X) hU).inv := by
    rw [← h]
    simp
  rw [reassoc_of% h', reassoc_of% hn]
  simp

/-- The composition isomorphism to degree `1` carries crossed crossings to the half-braiding. -/
theorem pairE_invComp (g : G) (P : R) (W₁ W₂ : C) (h₁ : component k γ g⁻¹ W₁)
    (h₂ : component k γ g W₂) (hU : component k γ 1 (W₁ ⊗ W₂)) :
    (pairE (chosen a g P) (chosen a g⁻¹ _) W₁ W₂ h₁ h₂).hom ≫
        (invComp a g P).f ▷ (W₁ ⊗ W₂) = (swap P (W₁ ⊗ W₂) hU).inv := by
  have hU' : component k γ (g⁻¹ * g) (W₁ ⊗ W₂) := component_tensor k ss γ h₁ h₂
  have h1 := isOver_compObjIso a g⁻¹ g P _ hU'
  have h2 := isOver_congr (inv_mul_cancel g) (fun m => chosen a m P) _ hU
  have h3 := isOver_oneIso a P _ hU
  rw [← comp_e_tensor (chosen a g P) (chosen a g⁻¹ _) (a g⁻¹) _ _ h₁ h₂ hU']
  change _ ≫ ((compObjIso a g⁻¹ g P).hom.f ≫ (eqToHom (congrArg (fun m => (chosen a m P).pt)
    (inv_mul_cancel g))).f ≫ ((oneIso a).hom.app P).f) ▷ (W₁ ⊗ W₂) = _
  refine (congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).trans
    (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
  refine (congrArg (· ≫ _) (whiskerLeft_id_f_comp _ P _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans ?_
  refine (congrArg (· ≫ _) (whiskerLeft_id_f_comp _ P _)).trans ?_
  exact h3.trans (whiskerLeft_id_f_comp _ P _)

/-- The crossed self-braiding of `T_g(Xᘁ)`, carried back to `Xᘁ`, and the braiding of `X` with
`Xᘁ` are related by the half-braiding of `Xᘁ`. -/
theorem dualTwist_hexagon (g : G) (X : R) (hX : component k γ g X.1)
    (hY : component k γ g⁻¹ ((family a g).obj (Xᘁ : R)).1)
    (E : (family a g).obj (Xᘁ : R) ⊗ X ⟶ 𝟙_ R) :
    ((cross a (X := (family a g).obj (Xᘁ : R)) hY
            ((family a g).obj (Xᘁ : R))).hom ≫
          invComp a g (Xᘁ : R) ▷ _) ▷ X ≫
        (α_ _ _ X).hom ≫ (Xᘁ : R) ◁ E ≫ (ρ_ _).hom =
      (α_ _ _ X).hom ≫ _ ◁ (cross a (X := X) hX (Xᘁ : R)).inv ≫
        (α_ _ X (Xᘁ : R)).inv ≫ E ▷ (Xᘁ : R) ≫ (λ_ _).hom := by
  refine RelativeCenter.Hom.ext ?_
  have hY' : component k γ g⁻¹ (chosen a g (Xᘁ : R)).pt.1 := hY
  have hX' : component k γ g X.1 := hX
  have hU : component k γ 1 ((chosen a g (Xᘁ : R)).pt.1 ⊗ X.1) := by
    simpa using component_tensor k ss γ hY' hX'
  have h := pairE_invComp a g (Xᘁ : R) _ X.1 hY' hX' hU
  exact comp_hexagon_aux a (Xᘁ : R) hU ((chosen a g (Xᘁ : R)).e X.1 hX) _
    (invComp a g (Xᘁ : R)).f E.f
    ((congrArg (· ≫ _) (pairE_hom _ _ _ _ _ _).symm).trans h)


variable [p : PivotalStructure (RelativeCenter (component k γ 1).ι)]

/-- The twist given by the right partial trace of the self-crossing. -/
def twist (g : G) (X : R) (hX : component k γ g X.1) : X ⟶ (family a g).obj X :=
  Pivotal.rightPartialTrace X (Xᘁ : R) (cross a (X := X) hX X).hom

/-- The twist of the translated dual, transported back through the action. -/
def dualTwist (g : G) (X : R) (hY : component k γ g⁻¹ ((family a g).obj (Xᘁ : R)).1) :
    (family a g).obj (Xᘁ : R) ⟶ (Xᘁ : R) :=
  twist a g⁻¹ _ hY ≫ invComp a g _

theorem dual_crossing_evaluation (g : G) (X : R) (hX : component k γ g X.1) :
    (family a g).obj (Xᘁ : R) ◁ twist a g X hX ≫
      (μIso a g (Xᘁ : R) X).hom ≫ (family a g).map (ε_ X (Xᘁ : R)) ≫ (εIso a g).inv =
      (cross a (X := X) hX (Xᘁ : R)).inv ≫ ε_ (Xᘁ : R) X := by
  refine ChosenPivotal.rightPartialTrace_comp_crossed_evaluation
    (cross a (X := X) hX X) (cross a (X := X) hX (Xᘁ : R)) _ ?_
  apply RelativeCenter.Hom.ext
  refine (map_comp_unit_whiskerRight a g X.1 hX (Xᘁ : R) X (ε_ X (Xᘁ : R))).trans ?_
  simp only [unitE, Iso.trans_hom, Iso.symm_hom, tensorE_inv, Category.assoc]
  rfl

end Crossing
end CatLib.SemisimpleGrading
