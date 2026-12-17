/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:53:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenterLeft
public import CatLib.FusionCategory.Center.InducedModuleEquivalence

/-! # The induced algebra and its left center in the doubled category

Kong–Runkel, Definition 2.6. The middle two factors cross by the inverse
braiding in the tensor product algebra. The left center then uses the
ordinary positive braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "R" => TensorFunctor.inducedUnitAlgebra a
local notation "ε" => a.counit.app (𝟙_ C)

/-- The augmentation of the underlying canonical algebra. -/
def augmentation : (Center.forget C).mapMon.obj (R) ⟶ Mon.mk (𝟙_ C) where
  hom := (ε)
  isMonHom_hom := {
    one_hom := by
      change (𝟙 _ ≫ η[(R).X].f) ≫ (ε) = 𝟙 _
      rw [Category.id_comp,inducedUnit_one_counit]
    mul_hom := by
      change (𝟙 _ ≫ μ[(R).X].f) ≫ (ε) = _
      rw [Category.id_comp]
      exact inducedUnit_mul_counit a }

variable [BraidedCategory C] (A : Mon C)

/-- The algebra (A × 1) ⊗ R, using the negative crossing. -/
def doubledAlgebra : Mon (Center C) :=
  letI := reverseBraiding (Center C)
  (Center.ofBraided C).mapMon.obj A ⊗ (R)

def doubledEvaluation : (doubledAlgebra a A).X.1 ⟶ A.X := A.X ◁ (ε) ≫ (ρ_ _).hom

def doubledMap : (Center.forget C).mapMon.obj (doubledAlgebra a A) ⟶ A := by
  let T := doubledAlgebra a A
  let U := (Center.ofBraided C).mapMon.obj A
  let := reverseBraiding (Center C)
  let := reverseBraiding C
  let S := (Center.forget C).mapMon.obj (R)
  let q : A ⊗ S ⟶ A := A ◁ augmentation a ≫ (ρ_ A).hom
  refine { hom := doubledEvaluation a A, isMonHom_hom := ⟨?_,?_⟩ }
  · have h := IsMonHom.one_hom q.hom
    rw [Mon.tensor_one] at h
    change (𝟙 _ ≫ η[T.X].f) ≫ q.hom = η[A.X]
    rw [Category.id_comp]
    change η[(U ⊗ (R)).X].f ≫ q.hom = _
    rw [Mon.tensor_one,Center.comp_f,Center.leftUnitor_inv_f,Center.tensor_f]
    change ((λ_ (𝟙_ C)).inv ≫ ((𝟙 _ ≫ η[A.X]) ⊗ₘ η[(R).X].f)) ≫ q.hom = _
    change ((λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ (𝟙 _ ≫ η[(R).X].f))) ≫ q.hom = _ at h
    simp only [Category.id_comp] at h ⊢
    exact h
  · have h := IsMonHom.mul_hom q.hom
    rw [Mon.tensor_mul] at h
    let w := tensorμ A.X S.X A.X S.X
    change (𝟙 _ ≫ μ[T.X].f) ≫ q.hom = (q.hom ⊗ₘ q.hom) ≫ μ[A.X]
    rw [Category.id_comp]
    have cross : (β_ (R).X U.X).hom.f = (β_ S.X A.X).hom := by
      change (Center.braiding U.X (R).X).inv.f = (U.X.2.β S.X).inv
      apply (cancel_epi (U.X.2.β S.X).hom).mp
      rw [Iso.hom_inv_id]
      exact congrArg Center.Hom.f (Center.braiding U.X (R).X).hom_inv_id
    have mid : (tensorμ U.X (R).X U.X (R).X).f = w := by
      simp only [w,tensorμ,Center.comp_f,Center.whiskerLeft_f,Center.whiskerRight_f,
        Center.associator_hom_f,Center.associator_inv_f,cross]
      rfl
    change μ[(U ⊗ (R)).X].f ≫ q.hom = _
    rw [Mon.tensor_mul,Center.comp_f,mid,Center.tensor_f]
    change (w ≫ ((𝟙 _ ≫ μ[A.X]) ⊗ₘ μ[(R).X].f)) ≫ q.hom = _
    change (w ≫ (μ[A.X] ⊗ₘ (𝟙 _ ≫ μ[(R).X].f))) ≫ q.hom = _ at h
    simp only [Category.id_comp] at h ⊢
    exact h

theorem doubledMap_hom : (doubledMap a A).hom = doubledEvaluation a A := rfl

variable [RightRigidCategory (Center C)]

def doubledIso : (doubledAlgebra a A).X ≅ I.obj A.X :=
  ModuleInternalHom.lineator (TensorFunctor.unitInternalHom a)
    ((Center.ofBraided C).obj A.X) (𝟙_ C) ≪≫ I.mapIso (ρ_ A.X)

theorem doubledIso_counit : (doubledIso a A).hom.f ≫ a.counit.app A.X = doubledEvaluation a A := by
  let Z := (Center.ofBraided C).obj A.X
  change (_ ≫ (I.map (ρ_ A.X).hom).f) ≫ a.counit.app A.X = _
  rw [Category.assoc]
  erw [a.counit.naturality,inducedLineator_counit_assoc]
  rfl

/-- Evaluation represents the right adjoint on the given object. -/
theorem doubled_bijective (X : Center C) : Function.Bijective
    (fun f : X ⟶ (doubledAlgebra a A).X => f.f ≫ doubledEvaluation a A) := by
  let b := (Iso.homCongr (Iso.refl X) (doubledIso a A)).trans (a.homEquiv X A.X).symm
  have h (f : X ⟶ (doubledAlgebra a A).X) : b f = f.f ≫ doubledEvaluation a A := by
    change (𝟙 X ≫ f ≫ (doubledIso a A).hom).f ≫ a.counit.app A.X = _
    rw [Category.id_comp,Center.comp_f,Category.assoc,doubledIso_counit]
  exact (funext h : ⇑b = _ ) ▸ b.bijective

theorem doubled_leftCenter (P : FullCenter A.X) :
    ∃ i : P.obj ⟶ (doubledAlgebra a A).X, IsLeftCenter i ∧ i.f ≫ doubledEvaluation a A = P.map := by
  have e : IsSplitEpi (ε) := IsSplitEpi.mk' ⟨_,inducedUnit_one_counit a⟩
  have ep (X : C) : Epi (X ◁ doubledEvaluation a A) := by
    let : IsSplitEpi (A.X ◁ (ε)) := inferInstanceAs (IsSplitEpi ((tensorLeft A.X).map (ε)))
    exact inferInstanceAs (Epi ((tensorLeft X).map (A.X ◁ (ε) ≫ (ρ_ A.X).hom)))
  apply FullCenter.isLeftCenter (doubledEvaluation a A) _ _ (doubled_bijective a A) ep P
  · have h := IsMonHom.one_hom (doubledMap a A).hom
    change (𝟙 _ ≫ η[(doubledAlgebra a A).X].f) ≫ _ = _ at h
    rwa [Category.id_comp,doubledMap_hom] at h
  · have h := IsMonHom.mul_hom (doubledMap a A).hom
    change (𝟙 _ ≫ μ[(doubledAlgebra a A).X].f) ≫ _ = _ at h
    rwa [Category.id_comp,doubledMap_hom] at h

end CatLib.FusionCenter
