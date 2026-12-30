/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:42:19 +08:00
-/
module

public import CatLib.CategoryTheory.CStarSubcategory
public import CatLib.CategoryTheory.Dagger.Norm

/-! # Norms and closed images of dagger functors

The C*-norm on each endomorphism algebra detects the norm of every
arrow by applying the C*-identity to its positive square. This also
makes the C*-structure unique once the dagger is fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:57:15 +08:00
-/

namespace CStarCategory
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] [CStarCategory C] [CStarCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (h : ∀ {X Y : C} (v : X ⟶ Y), F.map (dagger v) = dagger (F.map v))

attribute [local instance] endAlgebra

/-- A linear dagger functor gives a star homomorphism on endomorphisms.
Multiplication in both endomorphism rings is reverse composition. -/
def mapEndStar (h : ∀ {X Y : C} (v : X ⟶ Y), F.map (dagger v) = dagger (F.map v))
    (X : C) : End X →⋆ₙₐ[ℂ] End (F.obj X) where
  toNonUnitalAlgHom := (mapEndAlg F X).toNonUnitalAlgHom
  map_star' a := End.ext (h a.asHom)

include h in
/-- The local operator norm is nonincreasing under complex-linear dagger functors. -/
theorem norm_map_le {X Y : C} (u : X ⟶ Y) : norm (F.map u) ≤ norm u := by
  have le : norm (F.map (u ≫ dagger u)) ≤ norm (u ≫ dagger u) :=
    NonUnitalStarAlgHom.norm_apply_le (mapEndStar F h X) ⟨u ≫ dagger u⟩
  rw [F.map_comp,h] at le
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_comp_dagger (F.map u)).symm.le.trans (le.trans_eq (norm_comp_dagger u)))

include h in
/-- A faithful linear dagger functor preserves every morphism norm. -/
theorem norm_map_eq [F.Faithful] {X Y : C} (u : X ⟶ Y) : norm (F.map u) = norm u := by
  have inj : Function.Injective (mapEndStar F h X) := by
    intro a b e
    exact End.ext (F.map_injective (congrArg End.asHom e))
  have eq : norm (F.map (u ≫ dagger u)) = norm (u ≫ dagger u) :=
    NonUnitalStarAlgHom.norm_map (mapEndStar F h X) inj ⟨u ≫ dagger u⟩
  rw [F.map_comp,h] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_comp_dagger (F.map u)).symm.trans (eq.trans (norm_comp_dagger u)))

include h in
theorem faithful_iff_norm_map :
    F.Faithful ↔ ∀ {X Y : C} (f : X ⟶ Y), norm (F.map f) = norm f := by
  constructor
  · intro hf
    exact norm_map_eq F h
  · intro e
    constructor
    intro X Y f g w
    apply sub_eq_zero.mp
    rw [← norm_eq_zero_iff, ← e, F.map_sub, w, sub_self]
    exact (norm_eq_zero_iff _).2 rfl

include h in
theorem closedHomImages [F.Faithful] : ClosedHomImages F :=
  closedHomImages_of_isometric F (norm_map_eq F h)

end CStarCategory

namespace CStarCategory
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]

/-- A fixed dagger determines all C*-norms. -/
theorem norm_eq_of_dagger_eq {S T : CStarCategory C}
    (h : S.toDaggerCategory = T.toDaggerCategory) {X Y : C} (f : X ⟶ Y) :
    (T.homNorm X Y).norm f = (S.homNorm X Y).norm f := by
  have e {A B : C} (g : A ⟶ B) :
      (𝟭 C).map (S.dagger g) = T.dagger ((𝟭 C).map g) := by
    exact congrArg (fun d : DaggerCategory C => d.dagger g) h
  exact @norm_map_eq C C _ _ _ _ _ _ S T (𝟭 C) _ _ e _ X Y f

theorem toDaggerCategory_injective :
    Function.Injective (fun S : CStarCategory C => S.toDaggerCategory) := by
  intro S T h
  have n : T.homNorm = S.homNorm := by
    funext X Y
    have v := funext (norm_eq_of_dagger_eq (S := S) (T := T) h (X := X) (Y := Y))
    generalize T.homNorm X Y = a at v ⊢
    generalize S.homNorm X Y = b at v ⊢
    cases a
    cases b
    congr
  cases S
  cases T
  dsimp at h n
  cases h
  cases n
  rfl

/-- A faithful linear dagger realization in a C*-category has closed
morphism spaces exactly when the source dagger supports a C*-structure.
The norm is forced, even without finite-dimensionality. -/
theorem closedHomImages_iff_existsUnique {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B]
    [DaggerCategory B] [CStarCategory C] (F : B ⥤ C)
    [F.Additive] [F.Linear ℂ] [F.Faithful] (h : Unitary.PreservesDagger F) :
    ClosedHomImages F ↔ ∃! S : CStarCategory B, S.toDaggerCategory = (inferInstance : DaggerCategory B) := by
  constructor
  · intro w
    exact ⟨ofClosedHomImages F h w, rfl, fun T e => toDaggerCategory_injective e⟩
  · rintro ⟨S,d,_⟩
    have e {X Y : B} (f : X ⟶ Y) : F.map (S.dagger f) = dagger (F.map f) := by
      rw [show S.dagger f = dagger f from congrArg (fun a : DaggerCategory B => a.dagger f) d]
      exact h f
    exact closedHomImages F e

end CStarCategory
end CatLib
