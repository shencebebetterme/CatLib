/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:22:29 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.PositiveClosure
public import CatLib.FusionCategory.Center.AnnularTransferTensor
public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Unitarising a half-braiding

Average the identity as an arrow from the given central object to the
one with inverse adjoint crossings. The average is a sum of positive
partial traces with the identity as its tensor-unit summand. Its square
root conjugates the half-braiding to a unitary one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory FusionCenter
open CStarCategory UnitaryMonoidalCategory TensorIdentityAut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

/-- The inverse adjoint crossings live on the same underlying object. -/
def adjointCenter (Z : Center C) : Center C := ⟨Z.1, Crossing.dual Z.2⟩

def IsUnitaryCenter (Z : Center C) : Prop := ∀ X, IsUnitaryIso (Z.2.β X)

variable (p : PivotalStructure C)

theorem adjoint_unit (Z : Center C) :
    annularTransfer p ((adjointCenter Z).2.β (fusionUnitClass (C := C) ℂ).rep).inv Z (𝟙 Z.1) =
      𝟙 Z.1 := by
  let W := adjointCenter Z
  let e := fusionUnitClassRepIso (C := C) ℂ
  have test : e.hom ▷ W.1 ≫ (W.2.β (𝟙_ C)).inv =
      (W.2.β (fusionUnitClass (C := C) ℂ).rep).inv ≫ W.1 ◁ e.hom := by
    rw [Iso.eq_inv_comp,← assoc,← W.2.naturality,assoc,Iso.hom_inv_id,comp_id]
  refine (annularTransfer_iso p e _ _ test Z (𝟙 Z.1)).trans ?_
  have eq : (Z.2.β (𝟙_ C)).hom ≫ (𝟙_ C) ◁ (𝟙 Z.1) ≫ (W.2.β (𝟙_ C)).inv = 𝟙 _ := by
    rw [whiskerLeft_id,id_comp]
    change _ ≫ dagger (Z.2.β (𝟙_ C)).hom = _
    rw [HalfBraiding.β_unit_hom,DaggerCategory.dagger_comp,
      show dagger (λ_ Z.1).inv = (λ_ Z.1).hom from (leftUnitor_unitary _).symm,
      show dagger (ρ_ Z.1).hom = (ρ_ Z.1).inv from rightUnitor_unitary _]
    simp
  unfold annularTransfer
  rw [eq]
  have k := pivotalPartialRight_scalar p Z.1 (𝟙_ C) 1
  rw [one_smul,one_mul,pivotalDimension_unit_over,one_smul] at k
  exact k

theorem adjoint_positive (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep =
    (fusionFPDim ℂ i.rep : ℂ)) (Z : Center C) (i : SimpleClass C) :
    Positive ((fusionFPDim ℂ i.rep : ℂ) • annularTransfer p ((adjointCenter Z).2.β i.rep).inv
      Z (𝟙 Z.1) : Z.1 ⟶ Z.1) := by
  have h := fusionFPDim_rep_pos ℂ i
  apply Positive.real_smul _ h.le
  rw [annularTransfer,whiskerLeft_id,id_comp]
  exact positive_closure p h (hp i) (positive_square (Z.2.β i.rep).hom)

theorem invariant_metric [Fintype (SimpleClass C)] (hp : ∀ i : SimpleClass C,
    pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ)) (Z : Center C) :
    ∃ a : Z.1 ⟶ Z.1, Positive a ∧ IsIso a ∧ ∀ X : C,
      (Z.2.β X).hom ≫ X ◁ a ≫ dagger (Z.2.β X).hom = a ▷ X := by
  let f (i : SimpleClass C) : Z.1 ⟶ Z.1 := (fusionFPDim ℂ i.rep : ℂ) •
    annularTransfer p ((adjointCenter Z).2.β i.rep).inv Z (𝟙 Z.1)
  have unit : f (fusionUnitClass ℂ) = 𝟙 _ := by
    dsimp only [f]
    rw [adjoint_unit,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,
      Complex.ofReal_one,one_smul]
  refine ⟨∑ i, f i, Positive.sum _ f (adjoint_positive p hp Z),
    Positive.sum_iso f (adjoint_positive p hp Z) _ unit, ?_⟩
  obtain ⟨g,hg⟩ := annularAverage_central p hp Z (adjointCenter Z) (𝟙 Z.1)
  change g.f = ∑ i, f i at hg
  intro X
  rw [← hg,← assoc,← g.comm,assoc]
  change _ ≫ dagger (Z.2.β X).inv ≫ dagger (Z.2.β X).hom = _
  rw [← DaggerCategory.dagger_comp,Iso.hom_inv_id,DaggerCategory.dagger_id,comp_id]

/-- Every object of the algebraic Drinfeld center of a unitary fusion
category is isomorphic in the center to one with unitary crossings. -/
theorem unitarise_center (Z : Center C) :
    ∃ W : Center C, IsUnitaryCenter W ∧ Nonempty (Z ≅ W) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨q,⟨_,hq⟩,_⟩ := (pseudoUnitary C).existsUnique_positivePivot
  obtain ⟨a,h,i,k⟩ := invariant_metric q hq Z
  let := root_iso h
  let e := asIso (root h)
  have sq : e.hom ≫ e.hom = a := root_square h
  have sa : dagger e.hom = e.hom := (root_positive h).adjoint
  refine ⟨⟨Z.1,transportHalfBraiding Z.2 e⟩, ?_, ⟨transportCenterIso Z e⟩⟩
  intro X
  let d := (transportHalfBraiding Z.2 e).β X
  apply (cancel_epi d.hom).mp
  rw [d.hom_inv_id]
  change (e.inv ▷ X ≫ (Z.2.β X).hom ≫ X ◁ e.hom) ≫
    dagger (e.inv ▷ X ≫ (Z.2.β X).hom ≫ X ◁ e.hom) = 𝟙 _
  simp only [DaggerCategory.dagger_comp,dagger_whiskerRight,dagger_whiskerLeft,
    sa,self_adjoint_inv sa,assoc,← whiskerLeft_comp_assoc,sq]
  rw [← assoc (Z.2.β X).hom,← assoc ((Z.2.β X).hom ≫ X ◁ a),assoc (Z.2.β X).hom,
    k,← comp_whiskerRight,← comp_whiskerRight,← sq]
  simp

theorem unitary_unit : IsUnitaryCenter (𝟙_ (Center C)) := fun X =>
  IsUnitaryIso.trans (leftUnitor_unitary X) (rightUnitor_unitary X).symm

theorem IsUnitaryCenter.tensor {Z W : Center C} (h : IsUnitaryCenter Z)
    (k : IsUnitaryCenter W) : IsUnitaryCenter (Z ⊗ W) := by
  intro X
  rw [Center.tensor_β]
  refine IsUnitaryIso.trans (associator_unitary _ _ _)
    (IsUnitaryIso.trans ?_ (IsUnitaryIso.trans (associator_unitary _ _ _).symm
      (IsUnitaryIso.trans ?_ (associator_unitary _ _ _))))
  · change dagger (Z.1 ◁ (W.2.β X).hom) = Z.1 ◁ (W.2.β X).inv
    rw [dagger_whiskerLeft,k X]
  · change dagger ((Z.2.β X).hom ▷ W.1) = (Z.2.β X).inv ▷ W.1
    rw [dagger_whiskerRight,h X]

end CatLib.Unitary
