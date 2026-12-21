/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:56:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Inverse

/-! # Involutivity and the comparison between antipodes -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

open Integral

def dualComparison (X : C) : (ᘁX) ≅ (Xᘁ) :=
  p.iso.app (ᘁX) ≪≫ dualIso (lr X)

theorem dual_nat {X Y : C} (f : X ⟶ Y) :
    (ᘁf) ≫ (dualComparison p X).hom = (dualComparison p Y).hom ≫ fᘁ := by
  change (ᘁf) ≫ p.iso.hom.app (ᘁX) ≫ (lr X).homᘁ =
    (p.iso.hom.app (ᘁY) ≫ (lr Y).homᘁ) ≫ fᘁ
  erw [p.iso.hom.naturality_assoc (ᘁf),assoc (p.iso.hom.app (ᘁY))]
  change _ ≫ ((ᘁf)ᘁ)ᘁ ≫ _ = _
  rw [← comp_rightAdjointMate,← comp_rightAdjointMate,lr_nat]

theorem compare_iff :
    (∀ X, T.map (dualComparison p (T.obj X)).hom ≫ l.app X =
      r.app X ≫ (dualComparison p X).hom) ↔
    ∀ M : T.Algebra, T.map (dualComparison p M.A).hom ≫ l.action M =
      r.action M ≫ (dualComparison p M.A).hom := by
  constructor
  · intro h M
    rw [LeftAntipode.action,RightAntipode.action,← T.map_comp_assoc,← dual_nat,
      T.map_comp,assoc,h,assoc]
  · intro h X
    have e := congrArg (fun f => f ≫ (T.η.app X)ᘁ) (h (T.free.obj X))
    change (T.map (dualComparison p (T.obj X)).hom ≫ l.action (T.free.obj X)) ≫ _ =
      (r.action (T.free.obj X) ≫ (dualComparison p (T.obj X)).hom) ≫ _ at e
    rw [assoc,assoc,l.recover,← dual_nat,← assoc,r.recover] at e
    exact e

/-- Proposition 7.7(iv) with the duality identifications displayed. -/
theorem antipodes_iff : square l r p = 𝟙 T ↔
    ∀ X, T.map (dualComparison p (T.obj X)).hom ≫ l.app X =
      r.app X ≫ (dualComparison p X).hom := by
  let := preferred l r
  rw [compare_iff]
  constructor
  · intro h M
    obtain ⟨v,t⟩ := (forget_iff l r p).mp h
    let f : (ᘁM) ⟶ (Mᘁ) := v.iso.hom.app (ᘁM) ≫ (dualIso (lr M)).hom
    have w : f.f = (dualComparison p M.A).hom := by
      change (v.iso.hom.app (ᘁM)).f ≫ _ = _
      rw [t]
      rfl
    rw [← w]
    exact f.h
  · intro h
    rw [involutory_iff,lifts,sharp_eta]
    let g (M : T.Algebra) : (ᘁM) ⟶ (Mᘁ) := ⟨_,h M⟩
    let f (M : T.Algebra) : M ⟶ (dd l r).obj M :=
      (rl M).hom ≫ g (Mᘁ) ≫ (dualIso (lr (Mᘁ))).inv ≫ (dd l r).map (rl M).inv
    have w (M : T.Algebra) : (f M).f = p.iso.hom.app M.A := by
      let i := dualIso (lr (M.Aᘁ))
      change (rl M.A).hom ≫ (p.iso.hom.app _ ≫ i.hom) ≫ i.inv ≫
        (doubleDual C).map (rl M.A).inv = _
      erw [assoc (p.iso.hom.app _),i.hom_inv_id_assoc,← p.iso.hom.naturality (rl M.A).inv,
        ← assoc,Iso.hom_inv_id,id_comp]
    refine ⟨⟨f,?_⟩,fun M => (w M).trans (id_comp _).symm⟩
    intro M N u
    apply T.forget.map_injective
    change u.f ≫ (f N).f = (f M).f ≫ (doubleDual C).map u.f
    rw [w,w]
    exact p.iso.hom.naturality u.f

end CatLib.Bimonad.Sovereign
