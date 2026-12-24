/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:22:37 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Post
public import CatLib.CategoryTheory.Homological.Bar.Adjoint
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Base change for the central bar resolution

Transporting free central objects along the tensor functor computes
free relative central objects. The inverse isomorphism exists by
adjunction and requires no assumption that the functor be full.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] {R : D ⥤ C} (a : F ⊣ R)

open RelativeCenter
variable [RightRigidCategory D] (p : HopfDouble.Relative F) (q : HopfDouble.Relative (𝟭 C))
  (A : RelativeCenter (𝟭 C))

local notation "G" => comonad p
local notation "T" => comonad q
local notation "P" => centralPush F

variable (X : C)

/-- Compare the two free central objects on any object transported by the tensor functor. -/
def freeBaseChange : p.free.obj (F.obj X) ⟶ (P).obj (q.free.obj X) :=
  (p.adjunction.homEquiv (F.obj X) ((P).obj (q.free.obj X))).symm (F.map (q.unit X))

@[reassoc]
theorem unit_freeBaseChange :
    p.unit (F.obj X) ≫ (freeBaseChange p q X).f = F.map (q.unit X) :=
  (p.adjunction.homEquiv _ ((P).obj (q.free.obj X))).apply_symm_apply _

include a in
theorem freeBaseChange_iso : IsIso (freeBaseChange p q X) := by
  apply isIso_of_coyoneda_map_bijective
  intro B
  let e := ((pushAdjunction a).homEquiv (q.free.obj X) B).trans
    ((q.adjunction.homEquiv X ((centralLift a).obj B)).trans
      ((a.homEquiv X B.1).symm.trans
        (p.adjunction.homEquiv (F.obj X) B).symm))
  suffices (fun f => freeBaseChange p q X ≫ f) = e by rw [this]; exact e.bijective
  funext f
  apply (p.adjunction.homEquiv (F.obj X) B).injective
  dsimp only [e, Equiv.trans_apply]
  erw [(p.adjunction.homEquiv (F.obj X) B).apply_symm_apply]
  change p.unit (F.obj X) ≫ (freeBaseChange p q X).f ≫ f.f =
    (a.homEquiv X B.1).symm (q.unit X ≫
      ((pushAdjunction a).homEquiv (q.free.obj X) B f).f)
  rw [unit_freeBaseChange_assoc, pushAdjunction_apply]
  exact ((a.homEquiv X B.1).eq_symm_apply.mpr
    (a.homEquiv_naturality_left (q.unit X) f.f))

/-- Compare the two free central objects on a transported coefficient. -/
def baseChange : (G).obj ((P).obj A) ⟶ (P).obj ((T).obj A) :=
  freeBaseChange p q A.1

@[reassoc]
theorem unit_baseChange :
    p.unit (F.obj A.1) ≫ (baseChange p q A).f = F.map (q.unit A.1) :=
  unit_freeBaseChange p q A.1

include a in
theorem baseChange_iso : IsIso (baseChange p q A) :=
  freeBaseChange_iso a p q A.1

theorem baseChange_natural {A B : RelativeCenter (𝟭 C)} (f : A ⟶ B) :
    (G).map ((P).map f) ≫ baseChange p q B =
      baseChange p q A ≫ (P).map ((T).map f) := by
  apply (p.adjunction.homEquiv (F.obj A.1) ((P).obj ((T).obj B))).injective
  change p.unit _ ≫ p.map (F.map f.f) ≫ (baseChange p q B).f =
    p.unit _ ≫ (baseChange p q A).f ≫ F.map (q.map f.f)
  erw [← assoc, p.unit_natural, assoc, unit_baseChange, unit_baseChange_assoc,
    ← F.map_comp, ← F.map_comp, q.unit_natural]

theorem baseChange_counit :
    baseChange p q A ≫ (P).map ((T).ε.app A) = (G).ε.app ((P).obj A) := by
  apply (p.adjunction.homEquiv (F.obj A.1) ((P).obj A)).injective
  change p.unit _ ≫ (baseChange p q A).f ≫ F.map (q.counit A) =
    p.unit _ ≫ p.counit ((P).obj A)
  erw [unit_baseChange_assoc, ← F.map_comp, q.unit_counit, F.map_id]
  exact (p.unit_counit ((P).obj A)).symm

/-- Interchange the functor on coefficients with all the bar factors. -/
def interchange (a : F ⊣ R) : CatLib.Bar.Interchange (T).ε (G).ε (P) :=
  haveI := baseChange_iso a p q
  { iso := NatIso.ofComponents (fun X => asIso (baseChange p q X))
      (fun f => baseChange_natural p q f)
    counit X := baseChange_counit p q X }

end CatLib.DavydovYetter.Bar
