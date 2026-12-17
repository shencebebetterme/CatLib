/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:09:00 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Loops
public import CatLib.TwoCategory.StateSum.Pivotal.Circular
public import CatLib.TwoCategory.Biequivalence
public import CatLib.TwoCategory.Gray.End
public import CatLib.TwoCategory.Local.TrivialComponent

/-! # A full tensor subcategory of a category of loops

Pivotality and sphericity restrict along a full tensor embedding into the
category of loops at a simple object. One can realize the embedding in a
biequivalent bicategory, without transporting any of the pivotal data.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [Bicategory A] [Bicategory B]
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {X : A} {Y : B} {P : Planar B}

/-- Given `C ⥤ End(Y)` fully faithful and monoidal, restrict the planar
structure to a pivot on `C`. -/
def Compatible.restrict (c : Compatible P) (F : C ⥤ EndMonoidal Y)
    [F.Monoidal] [F.Full] [F.Faithful] : PivotalStructure C := by
  let := P.hasAdjoints
  let := endRigid Y
  exact (c.loopPivotal Y).restrict F

/-- A full tensor embedding into loops is enough to obstruct a compatible
planar structure, also on a biequivalent bicategory. -/
theorem Compatible.pivotal_of_biequivalence (c : Compatible P)
    (e : Biequivalence A B) (F : C ⥤ EndMonoidal X)
    [F.Monoidal] [F.Full] [F.Faithful] : AdmitsPivotalStructure C := by
  let : (onEnd e.functor X).IsEquivalence := e.isBiequivalence.onHom X X
  exact ⟨c.restrict (F ⋙ onEnd e.functor X)⟩

namespace Surface.Circular
variable [Strict B] {G : MonoidStructure B} {S : Surface G} (c : S.Circular)
    (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
    [SimpleObject G.unit] (lin : TensorLinear k G)

include c k lin in
/-- The pivot induced by the planar adjunctions at a simple object is
trace-spherical, with no sphericality hypothesis on the surface. -/
theorem loop_spherical (Y : B) [SimpleObject Y] [RightRigidCategory (Y ⟶ Y)] :
    (S.compatible.loopPivotal Y).IsTraceSpherical :=
  S.compatible.loopPivotal_trace_iff.mpr (fun _ u => c.loop_trace k lin u)

include c k lin in
/-- Sphericity descends to every full tensor subcategory of loops at `Y`. -/
theorem restrict_spherical [SimpleObject Y]
    (F : C ⥤ EndMonoidal Y) [F.Monoidal] [F.Full] [F.Faithful] :
    (S.compatible.restrict F).IsTraceSpherical := by
  let := S.planar.hasAdjoints
  let := endRigid Y
  exact (c.loop_spherical k lin Y).restrict F

include c k lin in
/-- A full tensor embedding into loops at a simple object in any
biequivalent presentation gives a spherical structure. -/
theorem spherical_of_biequivalence [∀ X Y : A, Abelian (X ⟶ Y)] [SimpleObject X]
    (e : Biequivalence A B) (F : C ⥤ EndMonoidal X)
    [F.Monoidal] [F.Full] [F.Faithful] : AdmitsSphericalStructure C := by
  let : (onEnd e.functor X).IsEquivalence := e.isBiequivalence.onHom X X
  let : SimpleObject (e.functor.obj X) := (e.simpleObject_iff X).mp inferInstance
  exact ⟨_, (c.restrict_spherical k lin (F ⋙ onEnd e.functor X)).isSpherical⟩

end Surface.Circular
end CatLib.TwoCategory.StateSum
