/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:50:37 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Associator

/-! # Pulling a coherent associator back through a fully faithful functor

A natural tensor comparison suffices. Construct the new associator on the
source by fullness, then reflect the pentagon through the comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {F : C ⥤ D}
    (c : two B F ≅ pair A ⋙ F)

/-- Collapse the left-associated product of images. -/
def multiplyLeft : three B F ≅ three A (𝟭 C) ⋙ F :=
  CategoryTheory.Functor.isoWhiskerRight (NatIso.prod c (Iso.refl F)) (pair B) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft ((pair A).prod (𝟭 C)) c

/-- Collapse the right-associated product of images. -/
def multiplyRight : other B F ≅ other A (𝟭 C) ⋙ F :=
  CategoryTheory.Functor.isoWhiskerLeft (triple C C C)
    (CategoryTheory.Functor.isoWhiskerRight (NatIso.prod (Iso.refl F) c) (pair B)) ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (triple C C C ⋙ (𝟭 C).prod (pair A)) c

variable (ff : F.FullyFaithful)

/-- The source associator determined by a comparison. -/
def pullAssociator (v : Constraint B) : Constraint A :=
  (ff.whiskeringRight ((C × C) × C)).preimageIso
    ((multiplyLeft c).symm ≪≫
      CategoryTheory.Functor.isoWhiskerLeft ((F.prod F).prod F) v ≪≫ multiplyRight c)

theorem compatible_pull (v : Constraint B) :
    Compatible (A := replace (pullAssociator c ff v)) (B := replace v) c := by
  let h := ff.whiskeringRight ((C × C) × C)
  let i := CategoryTheory.Functor.isoWhiskerLeft ((F.prod F).prod F) v
  have e : CategoryTheory.Functor.isoWhiskerRight (pullAssociator c ff v) F =
      (multiplyLeft c).symm ≪≫ i ≪≫ multiplyRight c := by
    apply Iso.ext
    exact h.map_preimage _
  have s : (multiplyLeft c).hom ≫
      (CategoryTheory.Functor.isoWhiskerRight (pullAssociator c ff v) F).hom =
        i.hom ≫ (multiplyRight c).hom := by simp [e]
  intro X Y Z
  have k := congrArg (fun t => t.app ((X,Y),Z)) s
  change (B.right (c.hom.app (X,Y)) (F.obj Z) ≫ c.hom.app (A.tensor X Y,Z)) ≫
      F.map ((pullAssociator c ff v).hom.app ((X,Y),Z)) =
      v.hom.app ((F.obj X,F.obj Y),F.obj Z) ≫ B.left (F.obj X) (c.hom.app (Y,Z)) ≫
        c.hom.app (X,A.tensor Y Z) at k
  rw [assoc] at k
  exact k

/-- The transported constraint satisfies the pentagon whenever the original does. -/
theorem pentagon_pull (v : Structures B) : Pentagon (pullAssociator c ff v.val) := by
  let p := ofCompatible _ (compatible_pull c ff v.val)
  let : F.Faithful := ff.faithful
  apply (pentagon_iff _).mpr
  intro Z W X Y
  exact p.pentagon W X Y Z (Coherent.pent (A := replace v.val) _ _ _ _)

/-- Pull a monoidal structure back through an arbitrary fully faithful functor with
a comparison between the bifunctors. -/
def pullStructure (v : Structures B) : Structures A :=
  ⟨pullAssociator c ff v.val, pentagon_pull c ff v⟩

theorem pullStructure_comparison (v : Structures B) :
    Nonempty ((replace (pullStructure c ff v).val).Comparison (replace v.val) F) :=
  ⟨ofCompatible _ (compatible_pull c ff v.val)⟩

theorem pullAssociator_unique (u : Constraint A) (v : Constraint B)
    (h : Compatible (A := replace u) (B := replace v) c) :
    pullAssociator c ff v = u := by
  apply Iso.ext
  refine NatTrans.ext (funext fun ⟨⟨X,Y⟩,Z⟩ => ff.map_injective ?_)
  have i : IsIso (B.right (c.hom.app (X,Y)) (F.obj Z)) := (B.tensorRight _).map_isIso _
  apply (cancel_epi (c.hom.app (A.tensor X Y,Z))).mp
  apply (cancel_epi (B.right (c.hom.app (X,Y)) (F.obj Z))).mp
  exact (compatible_pull c ff v X Y Z).trans (h X Y Z).symm

end CatLib.Twisting
