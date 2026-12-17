/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:02:05 +08:00
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Preservation of colimits from finite and filtered colimits

A coproduct is the filtered colimit of its finite subsums. The argument
works for any functor preserving finite and filtered colimits, with no
additivity or colimits assumed in the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe u

open CoproductsFromFiniteFiltered
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [HasColimits C]
    (F : C ⥤ D) [PreservesFiniteColimits F] [PreservesFilteredColimits F]

/-- A map out of the image of a direct sum is determined on the finite subsums. -/
theorem preservesSum {J : Type u} (f : J → C) : PreservesColimit (Discrete.functor f) F := by
  apply preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f)
  refine (isColimitMapCoconeCofanMkEquiv F f (Sigma.ι f)).symm ?_
  let X (s : Finset (Discrete J)) (x : s) := f x.val.as
  let c := finiteSubcoproductsCocone f
  let hc := isColimitOfPreserves F (isColimitFiniteSubproductsCocone f)
  let h (s : Finset (Discrete J)) := isColimitOfHasCoproductOfPreservesColimit F (X s)
  have inc (s : Finset (Discrete J)) (x : s) :
      F.map (Sigma.ι (X s) x) ≫ F.map (c.ι.app s) = F.map (Sigma.ι f x.val.as) := by
    rw [← F.map_comp]
    simp [X, c]
  let legs (t : Cofan fun j => F.obj (f j)) (s : Finset (Discrete J)) :
      Cofan (fun x : s => F.obj (X s x)) := Cofan.mk t.pt (fun x : s => t.inj x.val.as)
  have fac (t : Cofan fun j => F.obj (f j)) (s : Finset (Discrete J)) (x : s) :
      F.map (Sigma.ι (X s) x) ≫ (h s).desc (legs t s) = t.inj x.val.as :=
    (h s).fac (legs t s) ⟨x⟩
  let lift (t : Cofan fun j => F.obj (f j)) :
      Cocone (liftToFinsetObj (Discrete.functor f) ⋙ F) :=
    { pt := t.pt
      ι := {
        app := fun s => (h s).desc (legs t s)
        naturality := by
          intro s r i
          apply (h s).hom_ext
          rintro ⟨x⟩
          change F.map (Sigma.ι (X s) x) ≫ F.map _ ≫ _ = F.map (Sigma.ι (X s) x) ≫ _ ≫ 𝟙 _
          rw [← Category.assoc, ← F.map_comp, Category.comp_id]
          rw [fac]
          have eq := fac t r ⟨x.val, i.down.down x.property⟩
          simpa [X] using eq } }
  refine Cofan.IsColimit.mk _ (fun t => hc.desc (lift t)) ?_ ?_
  · intro t j
    let s := ({Discrete.mk j} : Finset (Discrete J))
    let x : s := ⟨Discrete.mk j, by simp [s]⟩
    change F.map (Sigma.ι f j) ≫ _ = _
    rw [← show _ = F.map (Sigma.ι f j) from inc s x, Category.assoc]
    exact (congrArg (F.map (Sigma.ι (X s) x) ≫ ·) (hc.fac (lift t) s)).trans
      (fac t s x)
  · intro t m hm
    apply hc.hom_ext
    intro s
    rw [hc.fac]
    apply (h s).hom_ext
    rintro ⟨x⟩
    rw [← Category.assoc]
    exact ((congrArg (· ≫ m) (inc s x)).trans (hm x.val.as)).trans (fac t s x).symm

/-- Commuting with finite and filtered colimits suffices for cocontinuity. -/
theorem preservesColimits : PreservesColimits F := by
  have h (J : Type u) : PreservesColimitsOfShape (Discrete J) F := by
    have := fun (f : J → C) => preservesSum F f
    exact preservesColimitsOfShape_of_discrete _
  exact preservesColimits_of_preservesCoequalizers_and_coproducts F

end CatLib.ModuleEilenbergWatts
