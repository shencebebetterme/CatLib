/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:38:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskFaces
public import CatLib.FusionCategory.Frobenius.DiskColumns

/-! # The five edges on finite invariant tensors

Each finite test uses a single tensor of the five pieces. The cyclic
term is evaluated after pivotal rotation, in the original category.
-/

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

open MonObj Hochschild

variable (p : PivotalStructure C) (a b d e s : Index I)
local notation "A" => part F a
local notation "B" => part F b
local notation "D" => part F d
local notation "E" => part F e
local notation "S" => part F s

def edge0 : objectFive F a b d e s ⟶ objectFour F (merge a b) d e s :=
  multiply F a b ▷ D ▷ E ▷ S

def edge1 : objectFive F a b d e s ⟶ objectFour F a (merge b d) e s :=
  ((α_ A B D).hom ≫ A ◁ multiply F b d) ▷ E ▷ S

def edge2 : objectFive F a b d e s ⟶ objectFour F a b (merge d e) s :=
  ((α_ (A ⊗ B) D E).hom ≫ (A ⊗ B) ◁ multiply F d e) ▷ S

def edge3 : objectFive F a b d e s ⟶ objectFour F a b d (merge e s) :=
  (α_ ((A ⊗ B) ⊗ D) E S).hom ≫ ((A ⊗ B) ⊗ D) ◁ multiply F e s

def seam : S ⊗ objectFour F a b d e ⟶ objectFour F (merge s a) b d e :=
  (α_ S ((A ⊗ B) ⊗ D) E).inv ≫
    ((α_ S (A ⊗ B) D).inv ≫ ((α_ S A B).inv ≫ multiply F s a ▷ B) ▷ D) ▷ E

def edge4 (v : 𝟙_ C ⟶ objectFive F a b d e s) :
    𝟙_ C ⟶ objectFour F (merge s a) b d e :=
  rotateForm p (objectFour F a b d e) S v ≫ seam F a b d e s

theorem cyclic_face (v : 𝟙_ C ⟶ objectFive F a b d e s) :
    (indRotation p).rot (((T ⊗ T) ⊗ T) ⊗ T) T (putFive F a b d e s v) ≫
      extend T (extend T (extend T μ[T])) =
    putFour F (merge s a) b d e (edge4 F p a b d e s v) := by
  have he := (((product_face F s a).act (inclusion F b)).act (inclusion F d)).act (inclusion F e)
  have rot : (indRotation p).rot (((T ⊗ T) ⊗ T) ⊗ T) T (putFive F a b d e s v) =
      (J).map (rotateForm p (objectFour F a b d e) S v) ≫
        P (inclusion F s) (alongFour F a b d e) :=
    IndTensor.rotation_pair ℂ p (alongFour F a b d e) (inclusion F s) v
  rw [rot]
  exact he.point _

theorem boundary_five (v : 𝟙_ C ⟶ objectFive F a b d e s) :
    Bar.boundary T (indRotation p) (Bimod.regular (Mon.mk T)) 3 (putFive F a b d e s v) =
    putFour F (merge a b) d e s (v ≫ edge0 F a b d e s) -
    putFour F a (merge b d) e s (v ≫ edge1 F a b d e s) +
    putFour F a b (merge d e) s (v ≫ edge2 F a b d e s) -
    putFour F a b d (merge e s) (v ≫ edge3 F a b d e s) +
    putFour F (merge s a) b d e (edge4 F p a b d e s v) := by
  rw [Bar.boundary_four,cyclic_face]
  refine congrArg (· + _) (congrArg₂ (· - ·) (congrArg₂ (· + ·)
    (congrArg₂ (· - ·) ?_ ?_) ?_) ?_)
  · exact ((((product_face F a b).right (inclusion F d)).right (inclusion F e)).right
      (inclusion F s)).point v
  · exact (((right_face F b d (inclusion F a)).right (inclusion F e)).right (inclusion F s)).point v
  · exact ((right_face F d e (P (inclusion F a) (inclusion F b))).right (inclusion F s)).point v
  · exact (right_face F e s (P (P (inclusion F a) (inclusion F b)) (inclusion F d))).point v

def Pentagon (u : FieldFour F) : Prop :=
  ∀ (a b d e s : Index I) (v : 𝟙_ C ⟶ objectFive F a b d e s),
    u (merge a b) d e s (v ≫ edge0 F a b d e s) -
    u a (merge b d) e s (v ≫ edge1 F a b d e s) +
    u a b (merge d e) s (v ≫ edge2 F a b d e s) -
    u a b d (merge e s) (v ≫ edge3 F a b d e s) +
    u (merge s a) b d e (edge4 F p a b d e s v) = 0

theorem pentagon_iff (u : FieldFour F) (ξ : Module.Dual ℂ (ChainsThree T))
    (hξ : ∀ a b d e v, ξ (putFour F a b d e v) = u a b d e v) :
    Pentagon F p u ↔ ξ.comp (Bar.boundary T (indRotation p) (Bimod.regular (Mon.mk T)) 3) = 0 := by
  constructor
  · intro h
    apply testFive F
    intro a b d e s v
    have eq := congrArg ξ (boundary_five F p a b d e s v)
    rw [map_add,map_sub,map_add,map_sub,hξ,hξ,hξ,hξ,hξ] at eq
    exact eq.trans (h _ _ _ _ _ _)
  · intro h a b d e s v
    have eq := congrArg ξ (boundary_five F p a b d e s v)
    rw [map_add,map_sub,map_add,map_sub,hξ,hξ,hξ,hξ,hξ] at eq
    exact eq.symm.trans (LinearMap.congr_fun h (putFive F a b d e s v))

end CatLib.Frobenius.Disk
