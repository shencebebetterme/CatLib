/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:51:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskSpelling

/-! # All five edges before and after the disk quotients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits IndTensor Semisimple
open BraidCoinvariants BraidCoinvariants.IndAlgebra ColoredBraid
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]

namespace Spelling
variable {a b d e s : Index I} (u : Spelling a) (v : Spelling b) (w : Spelling d)
    (x : Spelling e) (y : Spelling s)
local notation "A" => word F u.seq
local notation "B" => word F v.seq
local notation "D" => word F w.seq
local notation "E" => word F x.seq
local notation "S" => word F y.seq

def face0 : five F u v w x y ⟶ four F (join u v) w x y :=
  (cat F u v).hom ▷ D ▷ E ▷ S

def face1 : five F u v w x y ⟶ four F u (join v w) x y :=
  ((α_ A B D).hom ≫ A ◁ (cat F v w).hom) ▷ E ▷ S

def face2 : five F u v w x y ⟶ four F u v (join w x) y :=
  ((α_ (A ⊗ B) D E).hom ≫ (A ⊗ B) ◁ (cat F w x).hom) ▷ S

def face3 : five F u v w x y ⟶ four F u v w (join x y) :=
  (α_ ((A ⊗ B) ⊗ D) E S).hom ≫ ((A ⊗ B) ⊗ D) ◁ (cat F x y).hom

/-- Cross the last word to the front, then concatenate it with the first. -/
def face4 : five F u v w x y ⟶ four F (join y u) v w x :=
  (β_ (four F u v w x) S).hom ≫ (α_ S ((A ⊗ B) ⊗ D) E).inv ≫
    ((α_ S (A ⊗ B) D).inv ≫ ((α_ S A B).inv ≫ (cat F y u).hom ▷ B) ▷ D) ▷ E

theorem edge0_desc :
    q5 F u v w x y ≫ edge0 F a b d e s =
      face0 F u v w x y ≫ q4 F (join u v) w x y := by
  simp only [q5,q4,face0,edge0,tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom,
    out_multiply]

theorem edge1_desc :
    q5 F u v w x y ≫ edge1 F a b d e s =
      face1 F u v w x y ≫ q4 F u (join v w) x y := by
  simp only [q5,q4,face1,edge1,tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom,
    associator_naturality_assoc,tensorHom_comp_whiskerLeft,whiskerLeft_comp_tensorHom,
    out_multiply,Category.assoc]

theorem edge2_desc :
    q5 F u v w x y ≫ edge2 F a b d e s =
      face2 F u v w x y ≫ q4 F u v (join w x) y := by
  simp only [q5,q4,face2,edge2,tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom,
    associator_naturality_assoc,tensorHom_comp_whiskerLeft,whiskerLeft_comp_tensorHom,
    out_multiply,Category.assoc]

theorem edge3_desc :
    q5 F u v w x y ≫ edge3 F a b d e s =
      face3 F u v w x y ≫ q4 F u v w (join x y) := by
  simp only [q5,q4,face3,edge3,
    associator_naturality_assoc,tensorHom_comp_whiskerLeft,whiskerLeft_comp_tensorHom,
    out_multiply,Category.assoc]

theorem edge4_desc (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (z : 𝟙_ C ⟶ five F u v w x y) :
    edge4 F t.toPivotal a b d e s (z ≫ q5 F u v w x y) =
      (z ≫ face4 F u v w x y) ≫ q4 F (join y u) v w x := by
  rw [edge4,rotate_last_free t (twist_part F t ht s)]
  simp only [q5,q4,face4,seam,Category.assoc,BraidedCategory.braiding_naturality_assoc,
    associator_inv_naturality_assoc,tensorHom_comp_whiskerRight,whiskerRight_comp_tensorHom,
    out_multiply]

end Spelling
end CatLib.Frobenius.Disk
