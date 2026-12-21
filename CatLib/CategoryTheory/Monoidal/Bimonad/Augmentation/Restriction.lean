/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 21:50:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.FusionTransport

/-! # The equivalence on augmented left Hopf monads -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category CentralHopf
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace CentralBialg

def restrict (P : ObjectProperty (CentralBialg C)) (Q : ObjectProperty (Augmented C))
    (test : ∀ B : CentralBialg C, Q B.realize ↔ P B)
    (reg : ∀ A, Q A → Augmented.regular C A)
    (stable : ∀ {A B : Augmented C}, (A ≅ B) → (Q A ↔ Q B)) :
    P.FullSubcategory ≌ Q.FullSubcategory := by
  let F := Q.lift (P.ι ⋙ realization C) (fun B => (test B.obj).mpr B.property)
  have : F.EssSurj := by
    constructor
    intro A
    let h := reg A.obj A.property
    let e := A.obj.comparison h
    exact ⟨⟨A.obj.central h,(test _).mp ((stable e).mp A.property)⟩,
      ⟨ObjectProperty.isoMk _ e.symm⟩⟩
  have : F.IsEquivalence := by unfold F; exact { }
  exact F.asEquivalence

variable (C)

def left : ObjectProperty (CentralBialg C) := LeftHopf
def leftAugmented : ObjectProperty (Augmented C) := fun A => LeftFusionInvertible A.T

/-- Corollary 5.18(a), with no rigidity hypothesis on the underlying category. -/
def leftEquivalence : (left C).FullSubcategory ≌ (leftAugmented C).FullSubcategory :=
  restrict (left C) (leftAugmented C) (fun B => B.left_criterion.1.trans B.left_criterion.2)
    (fun A h => A.a.regular ((show LeftFusionInvertible A.T from h) _)) (fun e => Augmented.left_iff_iso e)

end CentralBialg
end CatLib.Bimonad
