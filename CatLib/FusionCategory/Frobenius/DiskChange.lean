/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:53:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskUnit

/-! # Replacing each face of the pentagon by an equivalent multiplication -/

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
local notation "J" => Ind.yoneda (C := C)

open Dilation
variable {I : Type} [Fintype I] (F : I → C) [HasBiproduct F]
local notation "T" => total (⨁ F)
local notation "P" => IndTensor.pair


open MonObj
variable (a b d e s : Index I)
local notation "A" => part F a
local notation "B" => part F b
local notation "D" => part F d
local notation "E" => part F e
local notation "S" => part F s


theorem right_change {a b x : Index I} {U : C} {X : Ind C} (y : (J).obj U ⟶ X)
    {m : part F a ⊗ part F b ⟶ part F x}
    (h : Carries (P (inclusion F a) (inclusion F b)) (inclusion F x) μ[T] m) :
    Carries (P (P y (inclusion F a)) (inclusion F b))
      (P y (inclusion F x)) (Hochschild.right T X)
      ((α_ U (part F a) (part F b)).hom ≫ U ◁ m) := by
  exact (show Carries (P (P y (inclusion F a)) (inclusion F b))
    (P y (P (inclusion F a) (inclusion F b))) (α_ X T T).hom (α_ U (part F a) (part F b)).hom
      from associate y _ _).comp (h.left y)

variable (v : 𝟙_ C ⟶ objectFive F a b d e s) {x : Index I}
local notation "i" => inclusion F

theorem change0 {m : A ⊗ B ⟶ part F x} (h : Carries (P (i a) (i b)) (i x) μ[T] m) :
    putFour F (merge a b) d e s (v ≫ edge0 F a b d e s) =
      putFour F x d e s (v ≫ m ▷ D ▷ E ▷ S) :=
  ((((product_face F a b).right (i d)).right (i e)).right (i s)).point v |>.symm.trans
    ((((h.right (i d)).right (i e)).right (i s)).point v)

theorem change1 {m : B ⊗ D ⟶ part F x} (h : Carries (P (i b) (i d)) (i x) μ[T] m) :
    putFour F a (merge b d) e s (v ≫ edge1 F a b d e s) =
      putFour F a x e s (v ≫ ((α_ A B D).hom ≫ A ◁ m) ▷ E ▷ S) :=
  (((right_face F b d (i a)).right (i e)).right (i s)).point v |>.symm.trans
    ((((right_change F (i a) h).right (i e)).right (i s)).point v)

theorem change2 {m : D ⊗ E ⟶ part F x} (h : Carries (P (i d) (i e)) (i x) μ[T] m) :
    putFour F a b (merge d e) s (v ≫ edge2 F a b d e s) =
      putFour F a b x s (v ≫ ((α_ (A ⊗ B) D E).hom ≫ (A ⊗ B) ◁ m) ▷ S) :=
  ((right_face F d e (P (i a) (i b))).right (i s)).point v |>.symm.trans
    (((right_change F (P (i a) (i b)) h).right (i s)).point v)

theorem change3 {m : E ⊗ S ⟶ part F x} (h : Carries (P (i e) (i s)) (i x) μ[T] m) :
    putFour F a b d (merge e s) (v ≫ edge3 F a b d e s) =
      putFour F a b d x (v ≫ (α_ ((A ⊗ B) ⊗ D) E S).hom ≫ ((A ⊗ B) ⊗ D) ◁ m) :=
  (right_face F e s (P (P (i a) (i b)) (i d))).point v |>.symm.trans
    ((right_change F (P (P (i a) (i b)) (i d)) h).point v)

theorem change4 (p : PivotalStructure C) {m : S ⊗ A ⟶ part F x}
    (h : Carries (P (i s) (i a)) (i x) μ[T] m) :
    putFour F (merge s a) b d e (edge4 F p a b d e s v) =
      putFour F x b d e (rotateForm p (objectFour F a b d e) S v ≫
        (α_ S ((A ⊗ B) ⊗ D) E).inv ≫
        ((α_ S (A ⊗ B) D).inv ≫ ((α_ S A B).inv ≫ m ▷ B) ▷ D) ▷ E) := by
  let w := rotateForm p (objectFour F a b d e) S v
  exact ((((product_face F s a).act (i b)).act (i d)).act (i e)).point w |>.symm.trans
    ((((h.act (i b)).act (i d)).act (i e)).point w)

end CatLib.Frobenius.Disk
