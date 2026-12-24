/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:07:29 +08:00
-/
module

public import CatLib.CategoryTheory.SeparableFunctor
public import Mathlib.CategoryTheory.Triangulated.Functor

/-! # Separable triangle functors detect distinguished triangles

The uniqueness argument for Chen, Lemma 4.4(3). Separability allows
one to lift a completion of the identity square, even when a functor
is not full. The lift need not have the given completion as its image.
-/

@[expose] public section
namespace CatLib.FunctorSeparation
open CategoryTheory Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} (s : FunctorSeparation F)

include s in
/-- A natural retraction on Hom sets sends the inverse of `F.map f`
to a two-sided inverse of `f`. -/
theorem isIso_of_map {X Y : C} (f : X ⟶ Y) [IsIso (F.map f)] : IsIso f := by
  refine ⟨s.lift (inv (F.map f)), ?_, ?_⟩
  · rw [← s.pre, IsIso.hom_inv_id, ← F.map_id, s.retract]
  · rw [← s.post, IsIso.inv_hom_id, ← F.map_id, s.retract]

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
  [F.CommShift ℤ] [F.IsTriangulated]

include s in
/-- Distinguished triangles are exactly those distinguished after applying
a separable triangle functor. No splitting of idempotents is needed. -/
theorem map_distinguished_iff (T : Triangle C) :
    F.mapTriangle.obj T ∈ distTriang D ↔ T ∈ distTriang C := by
  refine ⟨fun hT => ?_, F.map_distinguished T⟩
  obtain ⟨Z, g, h, mem⟩ := distinguished_cocone_triangle T.mor₁
  let U := Triangle.mk T.mor₁ g h
  have hU : F.mapTriangle.obj U ∈ distTriang D := F.map_distinguished _ mem
  obtain ⟨c, hc, hd⟩ := complete_distinguished_triangle_morphism _ _ hT hU
    (𝟙 _) (𝟙 _) (by simp [U])
  have a : F.map T.mor₂ ≫ c = F.map g := by simpa [U] using hc
  have b : F.map T.mor₃ = c ≫ F.map h := by
    apply (cancel_mono ((F.commShiftIso (1 : ℤ)).hom.app T.obj₁)).mp
    simpa [U, Category.assoc] using hd
  let p : T ⟶ U :=
    { hom₁ := 𝟙 _
      hom₂ := 𝟙 _
      hom₃ := s.lift c
      comm₁ := by simp [U]
      comm₂ := by
        change T.mor₂ ≫ s.lift c = 𝟙 _ ≫ g
        rw [← s.pre, a, s.retract, Category.id_comp]
      comm₃ := by
        change T.mor₃ ≫ (𝟙 _)⟦1⟧' = s.lift c ≫ h
        rw [← s.post, ← b, s.retract, (shiftFunctor C (1 : ℤ)).map_id, Category.comp_id] }
  have : IsIso (F.map p.hom₃) :=
    isIso₃_of_isIso₁₂ (F.mapTriangle.map p) hT hU (by dsimp [p]; infer_instance) (by dsimp [p]; infer_instance)
  have : IsIso p.hom₃ := s.isIso_of_map _
  have : IsIso p := by
    apply Triangle.isIso_of_isIsos
    · dsimp [p]; infer_instance
    · dsimp [p]; infer_instance
    · assumption
  exact isomorphic_distinguished U mem T (asIso p)

end CatLib.FunctorSeparation
