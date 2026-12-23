/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:27:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Relative

/-! # Restricting a family for the cross product of a pair -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : T.Algebra ⥤ T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable {X N : C}

abbrev cross (Q : T.Algebra ⥤ T.Algebra) := (F) ⋙ Q ⋙ (U)
abbrev Tests (Q : T.Algebra ⥤ T.Algebra) (X N : C) :=
  Family ((U) ⋙ tensorLeft X) (Q ⋙ (U)) N

def restrict (p : Family (tensorLeft X) (cross Q) N) : Tests Q X N where
  app M := p.app M.A ≫ (Q.map (action M)).f ▷ N
  naturality M L f := by
    have e : X ◁ f.f ≫ p.app L.A = p.app M.A ≫ (Q.map (T.free.map f.f)).f ▷ N :=
      p.naturality f.f
    change X ◁ f.f ≫ p.app L.A ≫ _ = (_ ≫ _) ≫ (Q.map f).f ▷ N
    rw [← assoc,e,assoc,assoc,← comp_whiskerRight,← comp_whiskerRight]
    have h : T.free.map f.f ≫ action L = action M ≫ f := Monad.Algebra.Hom.ext f.h
    exact congrArg (fun t => p.app M.A ≫ t.f ▷ N)
      (show Q.map (T.free.map f.f) ≫ Q.map (action L) = Q.map (action M) ≫ Q.map f by
        rw [← Q.map_comp,h,Q.map_comp])

def extend (p : Tests Q X N) : Family (tensorLeft X) (cross Q) N where
  app Y := X ◁ T.η.app Y ≫ p.app (T.free.obj Y)
  naturality Y Z f := by
    have e : X ◁ T.map f ≫ p.app (T.free.obj Z) =
        p.app (T.free.obj Y) ≫ (Q.map (T.free.map f)).f ▷ N := p.naturality (T.free.map f)
    change X ◁ f ≫ X ◁ T.η.app Z ≫ _ = (_ ≫ _) ≫ (Q.map (T.free.map f)).f ▷ N
    rw [← whiskerLeft_comp_assoc,T.unit_naturality C f,whiskerLeft_comp,assoc,e,assoc]

def equivalence (Q : T.Algebra ⥤ T.Algebra) (X N : C) :
    Family (tensorLeft X) (cross Q) N ≃ Tests Q X N where
  toFun := restrict
  invFun := extend
  left_inv p := by
    ext Y
    have e : X ◁ T.η.app Y ≫ p.app (T.obj Y) =
        p.app Y ≫ (Q.map (T.free.map (T.η.app Y))).f ▷ N := p.naturality _
    change X ◁ T.η.app Y ≫ p.app (T.obj Y) ≫ (Q.map (action (T.free.obj Y))).f ▷ N = _
    have h : T.free.map (T.η.app Y) ≫ action (T.free.obj Y) = 𝟙 _ :=
      Monad.Algebra.Hom.ext (T.right_unit Y)
    rw [← assoc,e,assoc,← comp_whiskerRight,← Monad.Algebra.comp_f,← Q.map_comp,h,Q.map_id]
    simp
    exact comp_id _
  right_inv p := by
    ext M
    have e : X ◁ M.a ≫ p.app M = p.app (T.free.obj M.A) ≫ (Q.map (action M)).f ▷ N :=
      p.naturality (action M)
    change (X ◁ T.η.app M.A ≫ p.app (T.free.obj M.A)) ≫ (Q.map (action M)).f ▷ N = _
    rw [assoc,← e,← whiskerLeft_comp_assoc,M.unit]
    simp

abbrev Base (Q : T.Algebra ⥤ T.Algebra) (X : C) :=
  Universal ((U) ⋙ tensorLeft X) (Q ⋙ (U))

def base (p : Universal (tensorLeft X) (cross Q)) : Base Q X where
  obj := p.obj
  part := restrict p.part
  bij N := by
    let e := (p.equiv N).trans (equivalence Q X N)
    suffices (restrict p.part).post (N := N) = e by rw [this]; exact e.bijective
    funext f
    ext M
    change (p.part.app M.A ≫ (Q.map (action M)).f ▷ _) ≫ (Q.obj M).A ◁ f =
      (p.part.app M.A ≫ (Q.obj (T.free.obj M.A)).A ◁ f) ≫ (Q.map (action M)).f ▷ N
    rw [assoc,assoc,whisker_exchange]

def fromBase (p : Base Q X) : Universal (tensorLeft X) (cross Q) where
  obj := p.obj
  part := extend p.part
  bij N := by
    let e := (p.equiv N).trans (equivalence Q X N).symm
    suffices (extend p.part).post (N := N) = e by rw [this]; exact e.bijective
    funext f
    ext Y
    exact assoc _ _ _

@[reassoc]
theorem base_free (p : Universal (tensorLeft X) (cross Q)) (Y : C) :
    X ◁ T.η.app Y ≫ (base p).part.app (T.free.obj Y) = p.part.app Y :=
  congrArg (fun z : Family (tensorLeft X) (cross Q) p.obj => z.app Y)
    ((equivalence Q X _).symm_apply_apply p.part)

end Pair
end CatLib.HopfDouble
