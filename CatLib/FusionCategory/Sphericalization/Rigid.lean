/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SelfDual
public import CatLib.CategoryTheory.Monoidal.Duality.Evaluation

/-! # Rigid duals and the tautological pivot for self-dual sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib
open CatLib.FusionCenter
open CatLib.SphericalCover (involution ofInvolution involution_sq isoMk)
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts monoidal

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] (sd : SelfDualSimples C)

private theorem comparison_mate_simple (S : C) [Simple S] :
    (comparison sd).hom.app (Sᘁ : C) =
      rightAdjointMate ((comparison sd).inv.app S) := by
  let p := comparison sd
  let e := (objectSelfDual sd S).some
  have eq : p.app S = selfDualLift e := Iso.ext (comparison_simple sd S e)
  apply (cancel_epi e.hom).mp
  calc
    _ = (p.app S).hom ≫ (doubleDual C).map e.hom := p.hom.naturality e.hom
    _ = e.hom ≫ rightAdjointMate (p.app S).inv := by rw [eq]; exact (selfDualLift_dual e).symm

/-- The natural comparison on a dual object is the inverse transpose of the
comparison on the object itself. -/
theorem comparison_mate (X : C) :
    (comparison sd).hom.app (Xᘁ : C) =
      rightAdjointMate ((comparison sd).inv.app X) := by
  classical
  let p := comparison sd
  let F := doubleDual C
  obtain ⟨n, J, ⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let V (i : Fin n) := (J i).rep
  let a (i : Fin n) := biproduct.ι V i ≫ e.inv
  let b (i : Fin n) := e.hom ≫ biproduct.π V i
  have sum : ∑ i, b i ≫ a i = 𝟙 X := by
    simp only [a, b, Category.assoc]
    rw [← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
  have sumdual := congrArg rightAdjointMate sum
  rw [rightMate_sum, rightAdjointMate_id] at sumdual
  simp only [comp_rightAdjointMate] at sumdual
  have test (i : Fin n) : (b i)ᘁ ≫ p.hom.app (Xᘁ : C) = (b i)ᘁ ≫ rightAdjointMate (p.inv.app X) := by
    have n₁ : (b i)ᘁ ≫ p.hom.app (Xᘁ : C) = p.hom.app ((V i)ᘁ : C) ≫ F.map ((b i)ᘁ) :=
      p.hom.naturality _
    have n₂ : F.map (b i) ≫ p.inv.app (V i) = p.inv.app X ≫ b i := p.inv.naturality _
    have n₃ := congrArg rightAdjointMate n₂
    simp only [comp_rightAdjointMate] at n₃
    rw [n₁, show p.hom.app ((V i)ᘁ : C) = _ from comparison_mate_simple sd (V i)]
    exact n₃
  calc
    _ = (∑ i, (a i)ᘁ ≫ (b i)ᘁ) ≫ p.hom.app (Xᘁ : C) := by rw [sumdual, Category.id_comp]
    _ = (∑ i, (a i)ᘁ ≫ (b i)ᘁ) ≫ rightAdjointMate (p.inv.app X) := by
      simp only [Preadditive.sum_comp, Category.assoc, test]
    _ = _ := by rw [sumdual, Category.id_comp]

/-- The chosen right dual in the spherical cover. -/
def rightDual (A : Cover sd) : Cover sd :=
  let p := comparison sd
  let u := involution p A
  ofInvolution p (A.objᘁ : C) (rightAdjointMate u) (by
    rw [← comp_rightAdjointMate, involution_sq, rightAdjointMate_id])

/-- Its lift component is exactly the inverse transpose. -/
theorem rightDual_component (A : Cover sd) :
    (rightDual sd A).lift.1.hom = rightAdjointMate A.lift.1.inv := by
  let p := comparison sd
  let u := involution p A
  have invEq : A.lift.1.inv = p.inv.app A.obj ≫ u := by
    apply (cancel_epi A.lift.1.hom).mp
    rw [Iso.hom_inv_id, ← Category.assoc]
    exact (involution_sq p A).symm
  change rightAdjointMate u ≫ p.hom.app (A.objᘁ : C) = rightAdjointMate A.lift.1.inv
  rw [invEq, comp_rightAdjointMate, show p.hom.app (A.objᘁ : C) = _ from comparison_mate sd A.obj]

/-- The ambient cups and caps are morphisms of the normalized lifts and give
the two triangle identities in the cover. -/
@[instance_reducible] def rightDualPairing (A : Cover sd) : ExactPairing A (rightDual sd A) where
  coevaluation' := ⟨η_ A.obj (A.objᘁ), by
    change η_ A.obj (A.objᘁ) ≫ (A.lift.1.hom ⊗ₘ (rightDual sd A).lift.1.hom) ≫ _ =
      (lift sd (𝟙_ C)).1.hom ≫ _
    rw [rightDual_component, lift_unit]
    exact lift_dual_cup A.lift.1⟩
  evaluation' := ⟨ε_ A.obj (A.objᘁ), by
    change ε_ A.obj (A.objᘁ) ≫ (lift sd (𝟙_ C)).1.hom =
      (((rightDual sd A).lift.1.hom ⊗ₘ A.lift.1.hom) ≫ _) ≫ _
    rw [rightDual_component, lift_unit]
    exact FusionCenter.lift_dual_cap A.lift.1⟩
  evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation A.obj (A.objᘁ))
  coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation A.obj (A.objᘁ))

@[instance_reducible] def coverRightRigid : RightRigidCategory (Cover sd) where
  rightDual A := {rightDual := rightDual sd A, exact := rightDualPairing sd A}

attribute [local instance] coverRightRigid

/-- Every lift is canonically isomorphic to its second right dual. -/
def bidualIso (A : Cover sd) : A ≅ (doubleDual (Cover sd)).obj A :=
  isoMk A.lift.1 (by
    have e : (rightDual sd A).lift.1 = (dualIso A.lift.1).symm :=
      Iso.ext (rightDual_component sd A)
    change A.lift.1.hom ≫ (rightDual sd (rightDual sd A)).lift.1.hom =
      A.lift.1.hom ≫ (doubleDual C).map A.lift.1.hom
    rw [rightDual_component, e]
    rfl)

/-- A right dual is also a left dual, using the bidual comparison. -/
@[instance_reducible] def coverRigid : RigidCategory (Cover sd) where
  rightDual := (coverRightRigid sd).rightDual
  leftDual A := {
    leftDual := rightDual sd A
    exact := @exactPairingCongrRight (Cover sd) _ _ (rightDual sd A) A
      (rightDual sd (rightDual sd A)) (rightDualPairing sd (rightDual sd A)) (bidualIso sd A) }

attribute [local instance] coverRigid

/-- Transposing an equivariant map is transposing its ambient map. -/
theorem rightMate_val {A B : Cover sd} (f : A ⟶ B) :
    (rightAdjointMate f).1 = rightAdjointMate f.1 := rfl

theorem doubleDual_map_val {A B : Cover sd} (f : A ⟶ B) :
    ((doubleDual (Cover sd)).map f).1 = (doubleDual C).map f.1 := rfl

/-- The double-dual tensor comparison in the cover forgets to the comparison
in the base category. -/
theorem doubleDualTensor_val (A B : Cover sd) :
    (doubleDualTensor A B).hom.1 = (doubleDualTensor A.obj B.obj).hom := rfl

/-- The lift on each object is its component of the pivotal isomorphism. -/
def coverPivotal : PivotalStructure (Cover sd) where
  iso := NatIso.ofComponents (bidualIso sd) fun f => Subtype.ext f.2
  tensor A B := Subtype.ext (by
    change (A.lift.1.hom ⊗ₘ B.lift.1.hom) ≫ (doubleDualTensor A.obj B.obj).hom =
      (A.lift.1.hom ⊗ₘ B.lift.1.hom) ≫ (doubleDualTensor A B).hom.1
    rw [doubleDualTensor_val])

/-- The forgetful functor takes the pivot trace to the base trace of the chosen
double-dual component. -/
theorem coverPivotal_dim_val (A : Cover sd) :
    ((coverPivotal sd).dim A).asHom.1 = (leftQuantumTrace A.lift.1.hom).asHom := rfl

end CatLib.SelfDualSphericalization
