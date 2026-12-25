/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:16:14 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Gluing

/-! # Coproducts and coequalizers of the cofree arrows

If `T` preserves a colimit, then the right adjoint on the glued
category also preserves that colimit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
namespace Gluing
open CommaExact
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] (T : C ⥤ C) [T.Additive]
local notation "A" => Comma (𝟭 C) T

local notation "B" => cofree T ⋙ Comma.fst (𝟭 C) T

variable {I : Type*} [Category* I] {F : I ⥤ C}

def leftPart (s : Cocone (F ⋙ B)) : Cocone F where
  pt := s.pt
  ι := {
    app i := biprod.inl ≫ s.ι.app i
    naturality i j f := by
      have e : biprod.map (F.map f) (T.map (F.map f)) ≫ s.ι.app j = s.ι.app i := s.w f
      simpa using (biprod.inl ≫= e) }

def rightPart (s : Cocone (F ⋙ B)) : Cocone (F ⋙ T) where
  pt := s.pt
  ι := {
    app i := biprod.inr ≫ s.ι.app i
    naturality i j f := by
      have e : biprod.map (F.map f) (T.map (F.map f)) ≫ s.ι.app j = s.ι.app i := s.w f
      simpa using (biprod.inr ≫= e) }

variable [PreservesColimit F T]

def sumColimit {c : Cocone F} (t : IsColimit c) : IsColimit ((B).mapCocone c) := by
  let h := isColimitOfPreserves T t
  refine IsColimit.mk (fun s => biprod.desc (t.desc (leftPart T s)) (h.desc (rightPart T s))) ?_ ?_
  · intro s i
    apply biprod.hom_ext'
    · change biprod.inl ≫ biprod.map (c.ι.app i) (T.map (c.ι.app i)) ≫ _ = _
      rw [biprod.inl_map_assoc, biprod.inl_desc]
      exact t.fac (leftPart T s) i
    · change biprod.inr ≫ biprod.map (c.ι.app i) (T.map (c.ι.app i)) ≫ _ = _
      rw [biprod.inr_map_assoc, biprod.inr_desc]
      exact h.fac (rightPart T s) i
  · intro s m hm
    apply biprod.hom_ext'
    · rw [biprod.inl_desc]
      apply t.hom_ext
      intro i
      rw [t.fac]
      change c.ι.app i ≫ biprod.inl ≫ m = biprod.inl ≫ s.ι.app i
      rw [← hm i]
      exact (biprod.inl_map_assoc (c.ι.app i) (T.map (c.ι.app i)) m).symm
    · rw [biprod.inr_desc]
      apply h.hom_ext
      intro i
      rw [h.fac]
      change T.map (c.ι.app i) ≫ biprod.inr ≫ m = biprod.inr ≫ s.ι.app i
      rw [← hm i]
      exact (biprod.inr_map_assoc (c.ι.app i) (T.map (c.ι.app i)) m).symm

instance cofree_preserves : PreservesColimit F (cofree T) where
  preserves t := ⟨Comma.fstSndJointlyReflectColimit (sumColimit T t) t⟩

instance cofree_preserves_all [PreservesColimitsOfSize.{v,w} T] :
    PreservesColimitsOfSize.{v,w} (cofree T) where
  preservesColimitsOfShape := {}

end Gluing

end CatLib.Endomorphisms
