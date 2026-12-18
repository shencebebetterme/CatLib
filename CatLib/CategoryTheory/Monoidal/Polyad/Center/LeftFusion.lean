/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:32:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Inverse

/-! # Left fusion for the graded centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
variable [RightRigidCategory C] [LeftRigidCategory C] [S.DualClosed]

/-- Slide the inner coend past a homogeneous test object. -/
def slide (p : g * h = k) (X Y : C) :
    (S.P g).ι ⋙ tensorLeft (X ⊗ S.obj h Y) ≅
      ((S.P g).ι ⋙ tensorLeft X) ⋙ tensorRight (S.obj k Y) :=
  NatIso.ofComponents (fun A =>
    (α_ _ _ _) ≪≫ (X ◁ᵢ asIso (S.cross p Y A.property)) ≪≫ (α_ _ _ _).symm) (by
    intro A B f
    change (X ⊗ S.obj h Y) ◁ f.hom ≫ (α_ _ _ _).hom ≫ X ◁ S.cross p Y B.property ≫
        (α_ _ _ _).inv = ((α_ _ _ _).hom ≫ X ◁ S.cross p Y A.property ≫ (α_ _ _ _).inv) ≫
        (X ◁ f.hom) ▷ _
    rw [associator_naturality_right_assoc,← whiskerLeft_comp_assoc,S.cross_nat p Y A.property,
      whiskerLeft_comp,assoc,associator_inv_naturality_middle,assoc,assoc])

theorem left_fusion (p : g * h = k) (X Y : C) :
    IsIso (S.split g X (S.obj h Y) ≫ S.obj g X ◁ S.mul p Y) := by
  let q := ((S.coend g X).tensor (S.obj k Y)).pre (S.slide p X Y)
  have e : S.split g X (S.obj h Y) ≫ S.obj g X ◁ S.mul p Y =
      ((S.coend g (X ⊗ S.obj h Y)).iso q).hom := by
    apply S.ext
    intro A a
    erw [whiskerLeft_comp,S.part_split_assoc,← id_tensorHom _ (S.mul p Y),stack_post,
      whiskerLeft_id,comp_id,S.part_mul]
    change _ = (S.coend g _).part.app ⟨A,a⟩ ≫ A ◁ (S.coend g _).desc q.part
    erw [Universal.fac]
    change stack _ _ = ((α_ _ _ _).hom ≫ X ◁ S.cross p Y a ≫ (α_ _ _ _).inv) ≫
      S.part X a ▷ _ ≫ (α_ _ _ _).hom
    rw [stack,assoc,assoc]
  rw [e]
  infer_instance

theorem leftHopf : S.polyad.LeftHopf := by
  intro i j l g h k p X Y
  exact S.left_fusion p X Y

end CatLib.GradedCentralizer
