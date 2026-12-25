/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:28:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.UniversalMap
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Closure
public import CatLib.CategoryTheory.Abelian.Kelly.Sketch.Nerve


/-! # Extending a model by a partial left adjoint

Corepresentability on the generators extends to their finite colimit
closure, using just the finite colimits in the given target category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Sketch
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable (k : Type u) [CommRing k]
  {X : Type u} [SmallCategory X] [Preadditive X] [Linear k X]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E]

variable {I : Type u} {r : I → Relation X} (H : X ⥤ E) [H.Additive] [H.Linear k]
  (h : Respects r H)

/-- Evaluation exhibits the required adjoint object on each free model. -/
def generatorCorep (A : X) :
    (nerve k H h ⋙ coyoneda.obj (op ((free k r).obj A))).CorepresentableBy (H.obj A) where
  homEquiv {Z} := (freeEquiv k H h A Z).symm.toEquiv
  homEquiv_comp g f := by
    apply (freeEquiv k H h A _).injective
    exact (LinearEquiv.apply_symm_apply _ _).trans
      ((freeEquiv_right k H h _ g).trans
        (congrArg (· ≫ g) (LinearEquiv.apply_symm_apply (freeEquiv k H h A _) f))).symm

variable [HasFiniteColimits E]

theorem defined (A : Completion k r) :
    (nerve k H h).leftAdjointObjIsDefined A.obj := by
  refine generated_induction k r (fun B => (nerve k H h).leftAdjointObjIsDefined B.obj)
    (fun a => (generatorCorep k H h a).isCorepresentable) ?_ ?_ A
  · intro B D e he
    rw [Functor.leftAdjointObjIsDefined_iff] at he ⊢
    have : (nerve k H h ⋙ coyoneda.obj (op ((generated k r).ι.obj B))).IsCorepresentable := he
    exact corepresentable_of_natIso _
      (Functor.isoWhiskerLeft _ (coyoneda.mapIso (((generated k r).ι.mapIso e).symm.op)))
  · intro J _ _ F c hc ih
    exact Functor.leftAdjointObjIsDefined_of_isColimit
      (isColimitOfPreserves (generated k r).ι hc) ih

/-- The canonical extension on the finite colimit closure. -/
def extend : Completion k r ⥤ E :=
  (nerve k H h).leftAdjointObjIsDefined.lift (generated k r).ι (defined k H h) ⋙
    (nerve k H h).partialLeftAdjoint

def pairing : Pairing (generated k r).ι (nerve k H h) (extend k H h) where
  app A Z := (nerve k H h).partialLeftAdjointHomEquiv
    (X := ⟨A.obj,defined k H h A⟩) (Y := Z)
  left {A B Z} f g := (nerve k H h).partialLeftAdjointHomEquiv_map_comp
    (X := ⟨A.obj,defined k H h A⟩) (X' := ⟨B.obj,defined k H h B⟩) (Y := Z)
    (ObjectProperty.homMk f.hom) g
  right {A Z W} g f := (nerve k H h).partialLeftAdjointHomEquiv_comp
    (X := ⟨A.obj,defined k H h A⟩) (Y := Z) (Y' := W) g f

theorem universal : (pairing k H h).Universal :=
  fun A Z => ((nerve k H h).partialLeftAdjointHomEquiv
    (X := ⟨A.obj,defined k H h A⟩) (Y := Z)).bijective

instance : PreservesFiniteColimits (extend k H h) := (universal k H h).preserves

instance : (extend k H h).Linear k := (universal k H h).linear k

end CatLib.Kelly.Sketch
