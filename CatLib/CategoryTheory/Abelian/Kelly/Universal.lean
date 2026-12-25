/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:17:13 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Restriction
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Category.ULift


/-! # Universal properties for small linear tensor products

The test categories have objects in the next universe, so the tests
include the full module category. Small targets are covered by lifting
their objects, leaving the morphisms unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {k : Type u} [CommRing k]
  {C D P Q : Type u} [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [SmallCategory P] [SmallCategory Q]
  [Preadditive P] [Preadditive Q] [Linear k P] [Linear k Q]

/-- Universality in finitely cocomplete linear categories, equation (3). -/
def IsKelly (T : Birex k C D P) : Prop :=
  ∀ (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
    [HasFiniteColimits A], (precompose T A).IsEquivalence

/-- Universality in abelian linear categories, as in §4. -/
def IsDeligne (T : Birex k C D P) : Prop :=
  ∀ (A : Type (u + 1)) [Category.{u} A] [Abelian A] [Linear k A],
    (precompose T A).IsEquivalence

theorem IsKelly.isDeligne {T : Birex k C D P} (h : IsKelly T) : IsDeligne T :=
  fun A _ _ _ => h A

/-- A triangle commuting up to isomorphism gives isomorphic restriction functors. -/
def triangle (T : Birex k C D P) (U : Birex k C D Q) (F : Rex k P Q)
    (e : T.obj ⋙ F.obj ≅ U.obj) (A : Type*) [Category* A] [Preadditive A] [Linear k A] :
    restrict F A ⋙ precompose T A ≅ precompose U A :=
  NatIso.ofComponents
    (fun G => ObjectProperty.isoMk _ (Functor.isoWhiskerRight e G.obj)) (by
      intro G H f
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      exact funext fun X => (f.hom.naturality (e.hom.app X)).symm)

theorem triangle_equivalence (T : Birex k C D P) (U : Birex k C D Q) (F : Rex k P Q)
    (e : T.obj ⋙ F.obj ≅ U.obj) (A : Type*) [Category* A] [Preadditive A] [Linear k A]
    [(precompose T A).IsEquivalence] [(precompose U A).IsEquivalence] :
    (restrict F A).IsEquivalence :=
  have := Functor.isEquivalence_of_iso (triangle T U F e A).symm
  Functor.isEquivalence_of_comp_right _ (precompose T A)

section Lift

attribute [local instance] uliftCategory

local instance raisedPreadditive : Preadditive (ULift.{u+1} Q) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.down ⟶ Y.down))
  add_comp X Y Z := Preadditive.add_comp X.down Y.down Z.down
  comp_add X Y Z := Preadditive.comp_add X.down Y.down Z.down

local instance raisedLinear : Linear k (ULift.{u+1} Q) where
  homModule X Y := inferInstanceAs (Module k (X.down ⟶ Y.down))
  smul_comp X Y Z := Linear.smul_comp X.down Y.down Z.down
  comp_smul X Y Z := Linear.comp_smul X.down Y.down Z.down

/-- Extend a bifunctor to a small target by applying universality to a
larger equivalent copy and transporting the resulting extension back. -/
theorem IsKelly.lift {T : Birex k C D P} (h : IsKelly T) [HasFiniteColimits Q]
    (U : Birex k C D Q) :
    ∃ F : Rex k P Q, Nonempty (T.obj ⋙ F.obj ≅ U.obj) := by
  let E : Q ≌ ULift.{u+1} Q := CategoryTheory.ULift.equivalence
  have : HasFiniteColimits (ULift.{u+1} Q) :=
    ⟨fun _ _ _ => Adjunction.hasColimitsOfShape_of_equivalence E.inverse⟩
  have up : rightExact k Q _ E.functor :=
    ⟨inferInstance,⟨fun _ _ => rfl⟩⟩
  have down : rightExact k _ Q E.inverse :=
    ⟨inferInstance,⟨fun _ _ => rfl⟩⟩
  let U' : Birex k C D (ULift.{u+1} Q) :=
    ⟨U.obj ⋙ E.functor,postcompose U.property up⟩
  let R := precompose T (ULift.{u+1} Q)
  have : R.IsEquivalence := h _
  let G := R.objPreimage U'
  let e : T.obj ⋙ G.obj ≅ U.obj ⋙ E.functor :=
    (bilinear k C D _).ι.mapIso (R.objObjPreimageIso U')
  exact ⟨⟨G.obj ⋙ E.inverse,comp G.property down⟩,⟨Functor.isoWhiskerRight e E.inverse⟩⟩

end Lift

end CatLib.Kelly
