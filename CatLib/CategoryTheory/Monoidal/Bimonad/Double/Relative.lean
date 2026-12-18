/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:31:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Universal
public import CatLib.CategoryTheory.MonadSections

/-! # Restriction to a monad's algebra category -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]

open MonadAlgebras

variable {T : Monad C} {X N : C}

def restrict (p : Family (tensorLeft X) T.toFunctor N) :
    Family (T.forget ⋙ tensorLeft X) T.forget N where
  app M := p.app M.A ≫ M.a ▷ N
  naturality M L f := by
    change X ◁ f.f ≫ p.app L.A ≫ L.a ▷ N = (_ ≫ _) ≫ f.f ▷ N
    have e : X ◁ f.f ≫ p.app L.A = p.app M.A ≫ T.map f.f ▷ N := p.naturality _
    rw [← assoc,e,assoc,assoc,← comp_whiskerRight,← comp_whiskerRight,f.h]

def extend (p : Family (T.forget ⋙ tensorLeft X) T.forget N) :
    Family (tensorLeft X) T.toFunctor N where
  app Y := X ◁ T.η.app Y ≫ p.app (T.free.obj Y)
  naturality Y Z f := by
    have e : X ◁ T.map f ≫ p.app (T.free.obj Z) = p.app (T.free.obj Y) ≫ T.map f ▷ N :=
      p.naturality (T.free.map f)
    change X ◁ f ≫ X ◁ T.η.app Z ≫ _ = (_ ≫ _) ≫ T.map f ▷ N
    rw [← whiskerLeft_comp_assoc,T.unit_naturality C f,whiskerLeft_comp,assoc,e,assoc]

def freeEquivalence (T : Monad C) (X N : C) :
    Family (tensorLeft X) T.toFunctor N ≃ Family (T.forget ⋙ tensorLeft X) T.forget N where
  toFun := restrict
  invFun := extend
  left_inv p := by
    ext Y
    have e : X ◁ T.η.app Y ≫ p.app (T.obj Y) =
        p.app Y ≫ T.map (T.η.app Y) ▷ N := p.naturality _
    change X ◁ T.η.app Y ≫ p.app (T.obj Y) ≫ T.μ.app Y ▷ N = _
    rw [← assoc,e,assoc,← comp_whiskerRight,T.right_unit]
    simp
  right_inv p := by
    ext M
    have e : X ◁ M.a ≫ p.app M = p.app (T.free.obj M.A) ≫ M.a ▷ N :=
      p.naturality (action M)
    change (X ◁ T.η.app M.A ≫ p.app (T.free.obj M.A)) ≫ M.a ▷ N = _
    rw [assoc,← e,← whiskerLeft_comp_assoc,M.unit]
    simp

def relative (P : Centralizer T.toFunctor) : Relative T.forget := fun X =>
  { obj := (P X).obj
    part := restrict (P X).part
    bij N := by
      let e := ((P X).equiv N).trans (freeEquivalence T X N)
      suffices (restrict (P X).part).post (N := N) = e by rw [this]; exact e.bijective
      funext f
      ext M
      change ((P X).part.app M.A ≫ M.a ▷ _) ≫ M.A ◁ f =
        ((P X).part.app M.A ≫ T.obj M.A ◁ f) ≫ M.a ▷ N
      rw [assoc,assoc,whisker_exchange] }

@[reassoc]
theorem relative_free (P : Centralizer T.toFunctor) (X Y : C) :
    X ◁ T.η.app Y ≫ (relative P X).part.app (T.free.obj Y) = (P X).part.app Y :=
  congrArg (fun z : Family (tensorLeft X) T.toFunctor (P X).obj => z.app Y)
    ((freeEquivalence T X _).symm_apply_apply (P X).part)

end CatLib.HopfDouble
