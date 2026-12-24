/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:47:25 +08:00
-/
module

public import CatLib.CategoryTheory.TriangleIdempotent
public import CatLib.CategoryTheory.TriangleRetract
public import CatLib.CategoryTheory.SeparableTriangles

/-! # Completing and splitting projectors on triangles

For a separable functor to a pretriangulated category, complete a
commuting square by lifting its third map. If the first two maps
are projectors, the defect of idempotence of the third one has
square zero. Correct the lift by a polynomial, then split the
resulting triangle projector in the original category.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Category Limits Preadditive Pretriangulated
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [Preadditive C] {X : C}

/-- The polynomial `3p² - 2p³` corrects an endomorphism whose idempotence
defect has square zero. It fixes every idempotent. -/
def correctProjector (p : X ⟶ X) : X ⟶ X :=
  let u := p ≫ p - p
  p + u - p ≫ u - p ≫ u

theorem correctProjector_idem (p : X ⟶ X)
    (h : (p ≫ p - p) ≫ (p ≫ p - p) = 0) :
    correctProjector p ≫ correctProjector p = correctProjector p := by
  let u := p ≫ p - p
  have pp : p ≫ p = p + u := (add_sub_cancel ..).symm
  have up : u ≫ p = p ≫ u := by simp [u, sub_comp, comp_sub]
  have uu : u ≫ u = 0 := h
  change (p + u - p ≫ u - p ≫ u) ≫ (p + u - p ≫ u - p ≫ u) =
    p + u - p ≫ u - p ≫ u
  simp only [sub_comp, comp_sub, add_comp, comp_add, assoc, up, reassoc_of% up, pp,
    reassoc_of% pp, uu, comp_zero]
  abel

end

namespace FunctorSeparation
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] {U : D ⥤ C} [U.CommShift ℤ] [U.Additive]
  (s : FunctorSeparation U)
include s

omit [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [U.Additive] in
/-- A square on triangles whose images are distinguished can be completed
by applying the natural retraction on Hom sets to a completion in `C`. -/
theorem complete_square {T S : Triangle D}
    (hT : U.mapTriangle.obj T ∈ distTriang C) (hS : U.mapTriangle.obj S ∈ distTriang C)
    (a : T.obj₁ ⟶ S.obj₁) (b : T.obj₂ ⟶ S.obj₂) (e : T.mor₁ ≫ b = a ≫ S.mor₁) :
    ∃ c : T.obj₃ ⟶ S.obj₃, T.mor₂ ≫ c = b ≫ S.mor₂ ∧
      T.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ S.mor₃ := by
  obtain ⟨c, hc, hd⟩ := complete_distinguished_triangle_morphism _ _ hT hS (U.map a) (U.map b)
    (by simpa using congrArg U.map e)
  refine ⟨s.lift c, ?_, ?_⟩
  · have h : U.map T.mor₂ ≫ c = U.map (b ≫ S.mor₂) := by rw [U.map_comp]; exact hc
    rw [← s.pre, h, s.retract]
  · have h : U.map (T.mor₃ ≫ a⟦(1 : ℤ)⟧') = c ≫ U.map S.mor₃ := by
      apply (cancel_mono ((U.commShiftIso (1 : ℤ)).hom.app S.obj₁)).mp
      simpa [assoc] using hd
    rw [← s.post, ← h, s.retract]

/-- Complete idempotent endomorphisms of the first two vertices to an
idempotent endomorphism of the triangle. -/
theorem complete_projector {T : Triangle D} (hT : U.mapTriangle.obj T ∈ distTriang C)
    (a : T.obj₁ ⟶ T.obj₁) (b : T.obj₂ ⟶ T.obj₂) (ha : a ≫ a = a) (hb : b ≫ b = b)
    (e : T.mor₁ ≫ b = a ≫ T.mor₁) :
    ∃ p : T ⟶ T, p.hom₁ = a ∧ p.hom₂ = b ∧ p ≫ p = p := by
  obtain ⟨c, hc, hd⟩ := s.complete_square hT hT a b e
  let p := Triangle.homMk T T a b c e hc hd
  let d := p ≫ p - p
  have d₁ : d.hom₁ = 0 := sub_eq_zero.mpr ha
  have d₂ : d.hom₂ = 0 := sub_eq_zero.mpr hb
  have dd : d ≫ d = 0 := by
    apply Triangle.hom_ext
    · change d.hom₁ ≫ d.hom₁ = 0
      rw [d₁, zero_comp]
    · change d.hom₂ ≫ d.hom₂ = 0
      rw [d₂, zero_comp]
    · change d.hom₃ ≫ d.hom₃ = 0
      have := s.faithful
      apply U.map_injective
      rw [U.map_comp, U.map_zero]
      refine SplitsIdempotentsAt.square_zero (rot_of_distTriang _ hT) _ ?_ ?_
      · change U.map T.mor₂ ≫ U.map d.hom₃ = 0
        rw [← U.map_comp, d.comm₂, d₂, zero_comp, U.map_zero]
      · change U.map d.hom₃ ≫ U.map T.mor₃ ≫ _ = 0
        rw [← U.map_comp_assoc, ← d.comm₃, d₁, Functor.map_zero, comp_zero, U.map_zero, zero_comp]
  refine ⟨correctProjector p, ?_, ?_, correctProjector_idem p dd⟩
  · change a + d.hom₁ - a ≫ d.hom₁ - a ≫ d.hom₁ = a
    simp [d₁]
  · change b + d.hom₂ - b ≫ d.hom₂ - b ≫ d.hom₂ = b
    simp [d₂]

variable [IsIdempotentComplete D]

/-- If an arrow is a retract of the first arrow of a triangle with
distinguished image, it too has a cone with distinguished image. -/
theorem cone_of_retract {T : Triangle D} (hT : U.mapTriangle.obj T ∈ distTriang C)
    {X Y : D} (f : X ⟶ Y) (e : RetractArrow f T.mor₁) :
    ∃ (Z : D) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      U.mapTriangle.obj (Triangle.mk f g h) ∈ distTriang C := by
  obtain ⟨p, h₁, h₂, hp⟩ := s.complete_projector hT (e.r.left ≫ e.i.left)
    (e.r.right ≫ e.i.right) (by simp) (by simp)
    (by rw [← assoc, ← e.r_w, assoc, ← e.i_w, assoc])
  obtain ⟨Z, i, r, hi, hr⟩ := IsIdempotentComplete.idempotents_split T.obj₃ p.hom₃
    (congrArg TriangleMorphism.hom₃ hp)
  let g := e.i.right ≫ T.mor₂ ≫ r
  let h := i ≫ T.mor₃ ≫ e.r.left⟦(1 : ℤ)⟧'
  let S := Triangle.mk f g h
  have a : g ≫ i = e.i.right ≫ T.mor₂ := by
    dsimp only [g]
    rw [assoc, assoc, hr, p.comm₂, h₂]
    simp
  have b : h ≫ e.i.left⟦(1 : ℤ)⟧' = i ≫ T.mor₃ := by
    dsimp only [h]
    rw [assoc, assoc, ← Functor.map_comp, ← h₁, p.comm₃, ← hr, ← assoc, ← assoc, hi, id_comp]
  have c : T.mor₂ ≫ r = e.r.right ≫ g := by
    dsimp only [g]
    rw [← assoc, ← h₂, ← p.comm₂_assoc, ← hr, assoc, hi, comp_id]
  have d : T.mor₃ ≫ e.r.left⟦(1 : ℤ)⟧' = r ≫ h := by
    dsimp only [h]
    rw [← assoc, hr, ← assoc, ← p.comm₃, h₁, assoc, ← Functor.map_comp]
    simp
  let I := Triangle.homMk S T e.i.left e.i.right i e.i_w.symm a b
  let R := Triangle.homMk T S e.r.left e.r.right r e.r_w.symm c d
  let t : Retract S T := ⟨I, R, Triangle.hom_ext _ _ e.retract_left e.retract_right hi⟩
  exact ⟨Z, g, h, distinguished_of_retract (t.map U.mapTriangle) hT⟩

variable [HasZeroObject D]

/-- A pretriangulation detected by a separable functor `U`. It suffices
to construct cones with distinguished image on arrows generating the
arrow category under retracts. -/
@[instance_reducible]
def pretriangulatedOfRetracts
    (cover : ∀ {X Y : D} (f : X ⟶ Y), ∃ T : Triangle D,
      U.mapTriangle.obj T ∈ distTriang C ∧ Nonempty (RetractArrow f T.mor₁)) :
    Pretriangulated D where
  distinguishedTriangles := U.mapTriangle.obj ⁻¹' (distTriang C)
  isomorphic_distinguished _ h _ e :=
    isomorphic_distinguished _ h _ (U.mapTriangle.mapIso e)
  contractible_distinguished X :=
    isomorphic_distinguished _ (contractible_distinguished (U.obj X)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) U.mapZeroObject
        (by simp; exact U.map_id X))
  distinguished_cocone_triangle f := by
    obtain ⟨T, hT, ⟨r⟩⟩ := cover f
    exact s.cone_of_retract hT f r
  rotate_distinguished_triangle T :=
    (rotate_distinguished_triangle (U.mapTriangle.obj T)).trans
      (distinguished_iff_of_iso (U.mapTriangleRotateIso.app T))
  complete_distinguished_triangle_morphism _ _ hT hS a b e :=
    s.complete_square hT hS a b e

end FunctorSeparation
end CatLib
