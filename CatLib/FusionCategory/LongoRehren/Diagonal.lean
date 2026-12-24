/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:32:05 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Weights
public import CatLib.CategoryTheory.Dagger.Deligne.Matrices
public import CatLib.CategoryTheory.Linear.MatrixWhiskering

/-! # The Longo–Rehren algebra on the diagonal object

In the additive envelope of pairs `C ⊠ C̅`, take one copy of each
`Xᵢ ⊠ X̅ᵢ`. The weighted orthogonal channels are the comultiplication
entries. Dagger gives the multiplication in the isometric-unit
normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory AdditiveEnvelope
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)

def diagonal : Mat_ (Pairs C) := ⟨I,fun i => line (R i).rep⟩

local notation "A" => diagonal R

def delta : A ⟶ A ⊗ A := fun a p => split (R a).rep (R p.1).rep (R p.2).rep

def counit : A ⟶ 𝟙_ (Mat_ (Pairs C)) := fun a _ => kernel (R a).rep (𝟙_ C)

theorem kernel_entry (a b : I) : kernel (R a).rep (R b).rep = (𝟙 A) a b := by
  by_cases n : a = b
  · subst b
    rw [Mat_.id_apply_self,kernel_of_unitary (Iso.refl (R a).rep)
      (DaggerCategory.dagger_id _),Iso.refl_hom,paired_id]
    rfl
  have t : ¬ Nonempty ((R a).rep ≅ (R b).rep) := fun e =>
    n (R.injective ((R a).of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr e).trans (R b).of_rep)))
  rw [Mat_.id_apply_of_ne _ _ _ n,kernel_of_disjoint t]

theorem delta_left : delta R ≫ counit R ▷ A = (λ_ A).inv := by
  apply (cancel_mono (λ_ A).hom).mp
  rw [Iso.inv_hom_id]
  funext a b
  rw [entry_leftUnitor,entry_whiskerRight]
  exact (counit_left R (R a).rep (R b).rep).trans (kernel_entry R _ _)

theorem delta_right : delta R ≫ A ◁ counit R = (ρ_ A).inv := by
  apply (cancel_mono (ρ_ A).hom).mp
  rw [Iso.inv_hom_id]
  funext a b
  rw [entry_rightUnitor,entry_whiskerLeft]
  exact (counit_right R (R a).rep (R b).rep).trans (kernel_entry R _ _)

theorem delta_assoc :
    delta R ≫ A ◁ delta R = delta R ≫ delta R ▷ A ≫ (α_ A A A).hom := by
  rw [← assoc]
  funext a ⟨i,j,k⟩
  rw [entry_associator,entry_whiskerRight,entry_whiskerLeft]
  exact (split_assoc R (R a).rep (R i).rep (R j).rep (R k).rep).symm

@[instance_reducible] def coalgebra : ComonObj (diagonal R) where
  counit := counit R
  comul := delta R
  counit_comul := delta_left R
  comul_counit := delta_right R
  comul_assoc := delta_assoc R

@[instance_reducible] def algebra : MonObj (diagonal R) where
  one := dagger (counit R)
  mul := dagger (delta R)
  one_mul := by
    simpa only [Iso.symm_inv,DaggerCategory.dagger_comp,dagger_whiskerRight,
      show dagger (λ_ A).inv = _ from (leftUnitor_unitary _).symm]
      using congrArg dagger (delta_left R)
  mul_one := by
    simpa only [Iso.symm_inv,DaggerCategory.dagger_comp,dagger_whiskerLeft,
      show dagger (ρ_ A).inv = _ from (rightUnitor_unitary _).symm]
      using congrArg dagger (delta_right R)
  mul_assoc := by
    have e := congrArg dagger ((cancel_mono (α_ A A A).hom).mp
      (show (delta R ≫ A ◁ delta R ≫ (α_ A A A).inv) ≫ (α_ A A A).hom =
          (delta R ≫ delta R ▷ A) ≫ (α_ A A A).hom from by
        rw [assoc,assoc,Iso.inv_hom_id,comp_id,delta_assoc,assoc]))
    simpa only [Iso.symm_inv,DaggerCategory.dagger_comp,dagger_whiskerRight,dagger_whiskerLeft,
      show dagger (α_ A A A).inv = _ from (associator_unitary _ _ _).symm,assoc] using e.symm

end CatLib.LongoRehren
