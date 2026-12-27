/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:06:04 +08:00
-/
module

public import Mathlib.CategoryTheory.Localization.Construction

/-! # Mapping into complete objects after localization

Suppose a completion preserves the morphisms inverted in a localization.
If the completion sends an arrow to an equivalence, restricting along
that arrow gives a bijection on maps into a complete object whenever
the arrow's codomain is complete. Only the specified two units have to
be invertible. The arrow itself need not be inverted by localization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

variable {C : Type*} [Category* C] {K : C ⥤ C} (η : 𝟭 C ⟶ K) {X Y Z : C}

/-- For a pointed endofunctor, extend across an arrow by applying the
endofunctor and then inverting the unit on the target. -/
theorem bijective_precomp_of_map_isIso (i : X ⟶ Y) [IsIso (K.map i)]
    [IsIso (η.app Y)] [IsIso (η.app Z)] :
    Function.Bijective (fun g : Y ⟶ Z => i ≫ g) := by
  constructor
  · intro g h eq
    have e : K.map g = K.map h := by
      apply (cancel_epi (K.map i)).mp
      rw [← K.map_comp, ← K.map_comp, show i ≫ g = i ≫ h from eq]
    apply (cancel_mono (η.app Z)).mp
    exact (η.naturality g).trans ((congrArg (η.app Y ≫ ·) e).trans (η.naturality h).symm)
  · intro f
    refine ⟨η.app Y ≫ inv (K.map i) ≫ K.map f ≫ inv (η.app Z), ?_⟩
    change i ≫ η.app Y ≫ _ = f
    rw [← Category.assoc, show i ≫ η.app Y = _ from η.naturality i, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Category.assoc, ← η.naturality f]
    simp

open Localization.Construction

/-- The extension criterion on the actual hom sets of the localized
category, including all zigzags through incomplete objects. -/
theorem bijective_precomp_localization (W : MorphismProperty C)
    (preserves : ∀ ⦃A B : C⦄ (f : A ⟶ B), W f → W (K.map f))
    (i : X ⟶ Y) (hi : W (K.map i)) (hY : W (η.app Y)) (hZ : W (η.app Z)) :
    Function.Bijective (fun g : W.Q.obj Y ⟶ W.Q.obj Z => W.Q.map i ≫ g) := by
  have inverts : W.IsInvertedBy (K ⋙ W.Q) := fun _ _ f hf =>
    W.Q_inverts _ (preserves f hf)
  let F := lift (K ⋙ W.Q) inverts
  let e : W.Q ⋙ F ≅ K ⋙ W.Q := eqToIso (fac (K ⋙ W.Q) inverts)
  let τ : W.Q ⋙ 𝟭 _ ⟶ W.Q ⋙ F := Functor.whiskerRight η W.Q ≫ e.inv
  let α : 𝟭 W.Localization ⟶ F := natTransExtension τ
  have unit (A : C) (h : W (η.app A)) : IsIso (α.app (W.Q.obj A)) := by
    have := W.Q_inverts _ h
    change IsIso (NatTransExtension.app τ (W.Q.obj A))
    rw [NatTransExtension.app_eq]
    change IsIso (W.Q.map (η.app A) ≫ e.inv.app A)
    infer_instance
  have := unit Y hY
  have := unit Z hZ
  have : IsIso (F.map (W.Q.map i)) := by
    have := W.Q_inverts _ hi
    have eq : F.map (W.Q.map i) = e.hom.app X ≫ W.Q.map (K.map i) ≫ e.inv.app Y := by
      change (W.Q ⋙ F).map i = e.hom.app X ≫ (K ⋙ W.Q).map i ≫ e.inv.app Y
      rw [← Category.assoc, ← e.hom.naturality i]
      simp
    rw [eq]
    infer_instance
  exact bijective_precomp_of_map_isIso α (W.Q.map i)

end CatLib
