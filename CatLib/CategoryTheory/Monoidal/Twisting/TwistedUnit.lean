/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:55:48 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Unital
public import CatLib.CategoryTheory.Monoidal.Twisting.Orbits

/-! # Units on the twisted tensor product

The original unit is still a cancellable idempotent. Reconstruct both unitors
for the new associator using the same multiplication, then compare gauges with
unital monoidal functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

open MonoidalCategory

variable {A : TensorReassociation C} {I : C} (U : A.Saavedra I)
    (u v : Structures A)

/-- No normalization condition on the twist is necessary to recover a unit. -/
def twistedUnit : (replace u.val).LR I :=
  (show (replace u.val).Saavedra I from ⟨U.mul,U.left,U.right⟩).toLR

theorem twistedUnit_self : (twistedUnit U u).left.hom.app I = U.mul.hom :=
  congrArg (fun S : (replace u.val).Saavedra I => S.mul.hom)
    (Saavedra.toLR_toSaavedra (A := replace u.val) ⟨U.mul,U.left,U.right⟩)

theorem twistedUnit_unique (V : (replace u.val).LR I) (h : V.left.hom.app I = U.mul.hom) :
    V = twistedUnit U u := LR.ext_left (h.trans (twistedUnit_self U u).symm)

/-- The full twisted monoidal category. -/
@[instance_reducible] def monoidal : MonoidalCategory C := (twistedUnit U u).monoidal

theorem monoidal_associator (X Y Z : C) :
    (@MonoidalCategoryStruct.associator C _ (monoidal U u).toMonoidalCategoryStruct X Y Z).hom =
      u.val.hom.app ((X,Y),Z) := rfl

/-- Identity equivalences between twists with the reconstructed unitors. -/
def identityEquiv :
    @CategoryTheory.Functor.Monoidal C _ (monoidal U u) C _ (monoidal U v) (𝟭 C) ≃
      (replace u.val).Comparison (replace v.val) (𝟭 C) :=
  @comparisonEquiv C C _ _ (monoidal U u) (monoidal U v) (𝟭 C) (Iso.refl I)

/-- The relation used to define `h³` includes compatibility with both unitors. -/
theorem related_iff_unital : Related u v ↔ Nonempty
    (@CategoryTheory.Functor.Monoidal C _ (monoidal U u) C _ (monoidal U v) (𝟭 C)) :=
  (identityEquiv U u v).symm.nonempty_congr

variable (C) [MonoidalCategory C]

/-- Recover a Saavedra unit directly from a Mathlib monoidal category. -/
def baseUnit : (ofMonoidal C).Saavedra (𝟙_ C) :=
  Saavedra.ofUnitors
    (NatIso.ofComponents (fun X => λ_ X) (fun f => by
      simpa only [ofMonoidal, TensorReassociation.tensorLeft, left, id_tensorHom,
        CategoryTheory.Functor.id_map] using leftUnitor_naturality f))
    (NatIso.ofComponents (fun X => ρ_ X) (fun f => by
      simpa only [ofMonoidal, TensorReassociation.tensorRight, right, tensorHom_id,
        CategoryTheory.Functor.id_map] using rightUnitor_naturality f))

variable {C}

/-- A ternary cocycle on a Mathlib monoidal category gives a new
monoidal structure with the same tensor bifunctor and the same unit object. -/
@[instance_reducible] def ofThreeCycle (a : Aut (three (ofMonoidal C) (𝟭 C)))
    (h : ThreeCycle (ofMonoidal C) a) : MonoidalCategory C :=
  monoidal (baseUnit C) ((associatorEquiv (ofMonoidal C)).symm ⟨a,h⟩)

theorem ofThreeCycle_hom (a : Aut (three (ofMonoidal C) (𝟭 C)))
    (h : ThreeCycle (ofMonoidal C) a) (X Y Z : C) :
    (@MonoidalCategoryStruct.associator C _ (ofThreeCycle a h).toMonoidalCategoryStruct X Y Z).hom =
      a.asIso.inv.app ((X,Y),Z) ≫ (α_ X Y Z).hom := rfl

end CatLib.Twisting
