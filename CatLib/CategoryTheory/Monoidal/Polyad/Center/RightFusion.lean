/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:34:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Transpose
public import Mathlib.CategoryTheory.Yoneda

/-! # Right fusion for the graded centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
variable [RightRigidCategory C] [LeftRigidCategory C] [S.DualClosed]
    (p : g * h = k) (X Y : C) {M : C}

def changeTest (a : S.P g A) (Z M : C) :
    (Z ⟶ A ⊗ ((ᘁ(S.obj k X)) ⊗ M)) ≃ (S.obj h X ⊗ Z ⟶ A ⊗ M) := by
  have q : g⁻¹ * k = h := by rw [← p,inv_mul_cancel_left]
  have b := DualClosed.right (S := S) a
  refine Equiv.ofBijective _ (pull_bijective (S.cross p X a) (S.cross q X b) ?_ Z M)
  rw [← S.cross_tensor q (mul_inv_cancel g) (one_mul k) p,← S.cross_nat _ _ _ S.one,S.cross_one]

def rf : S.obj g (S.obj h X ⊗ Y) ⟶ S.obj k X ⊗ S.obj g Y :=
  S.split g _ Y ≫ S.mul p X ▷ S.obj g Y

omit [S.DualClosed] in
theorem rf_fac (a : S.P g A) (d : S.obj g Y ⟶ (ᘁ(S.obj k X)) ⊗ M) :
    S.part (S.obj h X ⊗ Y) a ≫ A ◁ (S.rf p X Y ≫
        (tensorLeftHomEquiv _ (ᘁ(S.obj k X)) (S.obj k X) M).symm d) =
      (α_ _ _ _).hom ≫ pull (S.cross p X a) (S.part Y a ≫ A ◁ d) (evaluate (S.obj k X) M) := by
  rw [rf,whiskerLeft_comp,whiskerLeft_comp,assoc,S.part_split_assoc,
    ← assoc (stack _ _),← tensorHom_id (S.mul p X),stack_post,S.part_mul,whiskerLeft_id,comp_id,
    pull_post,stack,pull]
  simp only [assoc]
  rfl

def transposed (u : S.obj g (S.obj h X ⊗ Y) ⟶ M) (a : S.P g A) :
    Y ⊗ A ⟶ A ⊗ ((ᘁ(S.obj k X)) ⊗ M) :=
  (S.changeTest p X a _ M).symm
    ((α_ _ _ _).inv ≫ S.part (S.obj h X ⊗ Y) a ≫ A ◁ u)

theorem transposed_fac (u : S.obj g (S.obj h X ⊗ Y) ⟶ M) (a : S.P g A) :
    pull (S.cross p X a) (S.transposed p X Y u a) (evaluate (S.obj k X) M) =
      (α_ _ _ _).inv ≫ S.part (S.obj h X ⊗ Y) a ≫ A ◁ u :=
  (S.changeTest p X a _ M).apply_symm_apply _

theorem transposed_nat (u : S.obj g (S.obj h X ⊗ Y) ⟶ M) (a : S.P g A) (b : S.P g B) (f : A ⟶ B) :
    Y ◁ f ≫ S.transposed p X Y u b =
      S.transposed p X Y u a ≫ f ▷ ((ᘁ(S.obj k X)) ⊗ M) := by
  apply (S.changeTest p X b (Y ⊗ A) M).injective
  change pull (S.cross p X b) _ (evaluate (S.obj k X) M) =
    pull (S.cross p X b) _ (evaluate (S.obj k X) M)
  rw [pull_pre,pull_test _ _ _ _ _ (S.cross_nat p X a b f),S.transposed_fac,S.transposed_fac,
    associator_inv_naturality_right_assoc,S.natural_assoc _ a,← whisker_exchange,assoc,assoc]

theorem right_fusion : IsIso (S.rf p X Y) := by
  apply isIso_of_coyoneda_map_bijective
  intro M
  refine (Function.Bijective.of_comp_iff _
    (tensorLeftHomEquiv (S.obj g Y) (ᘁ(S.obj k X)) (S.obj k X) M).symm.bijective).mp ⟨?_,?_⟩
  · intro d e he
    apply S.ext
    intro A a
    apply (S.changeTest p X a (Y ⊗ A) M).injective
    apply (cancel_epi (α_ (S.obj h X) Y A).hom).mp
    exact (S.rf_fac p X Y a d).symm.trans
      ((congrArg (fun z => S.part (S.obj h X ⊗ Y) a ≫ A ◁ z) he).trans (S.rf_fac p X Y a e))
  · intro u
    let d := S.desc (fun _ a => S.transposed p X Y u a) (fun _ _ => S.transposed_nat p X Y u)
    refine ⟨d,?_⟩
    apply S.ext
    intro A a
    dsimp only [Function.comp_apply,d]
    erw [S.rf_fac,S.fac,S.transposed_fac,Iso.hom_inv_id_assoc]

theorem rightHopf : S.polyad.RightHopf := by
  intro i j l g h k p X Y
  exact S.right_fusion p X Y

end CatLib.GradedCentralizer
