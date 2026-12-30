/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:40:16 +08:00
-/
module

public import CatLib.CategoryTheory.CStarEnd
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Closed dagger subcategories of C*-categories

A faithful linear dagger functor into a C*-category induces a C*-structure
on its source exactly when its maps on Hom spaces have closed image.
This includes full embeddings and finite-dimensional Hom spaces. The image of each
endomorphism algebra is a closed star subalgebra. Its inclusion reflects
positivity, which gives a square root inside the subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {B C : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [DaggerCategory B]
  [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  (F : B ⥤ C) [F.Additive] [F.Linear ℂ] [F.Faithful]
  (adj : ∀ {X Y : B} (f : X ⟶ Y), F.map (dagger f) = dagger (F.map f))

/-- The map on endomorphisms is an algebra homomorphism `End(X) → End(FX)`. -/
def mapEndAlg (X : B) : End X →ₐ[ℂ] End (F.obj X) where
  __ := F.mapEnd X
  map_zero' := End.ext (F.map_zero X X)
  map_add' a b := End.ext (F.map_add)
  commutes' r := End.ext (by simp [Algebra.algebraMap_eq_smul_one])

/-- Closed images on all morphism spaces. This uses only the target norms. -/
def ClosedHomImages : Prop :=
  ∀ X Y : B, letI := homNormedAddCommGroup (F.obj X) (F.obj Y)
             IsClosed (Set.range (fun f : X ⟶ Y => F.map f))

omit [DaggerCategory B] [F.Faithful] in
theorem closedHomImages_of_finite [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)] :
    ClosedHomImages F := by
  intro X Y
  let := homNormedAddCommGroup (F.obj X) (F.obj Y)
  let := homNormedSpace (F.obj X) (F.obj Y)
  exact (LinearMap.range (F.mapLinearMap ℂ (X := X) (Y := Y))).closed_of_finiteDimensional

omit [Preadditive B] [Linear ℂ B] [DaggerCategory B] [F.Additive] [F.Linear ℂ] [F.Faithful] in
theorem closedHomImages_of_full [F.Full] : ClosedHomImages F := by
  intro X Y
  let := homNormedAddCommGroup (F.obj X) (F.obj Y)
  rw [Set.range_eq_univ.mpr F.map_surjective]
  exact isClosed_univ

variable (closed : ClosedHomImages F)
include adj closed

/-- If `f : X → Y`, then `f† f = a† a` for an endomorphism of `X` in the
source category. The positive cone of the endomorphism image is inherited. -/
theorem comp_dagger_positive_of_closed {X Y : B} (f : X ⟶ Y) :
    ∃ a : X ⟶ X, f ≫ dagger f = a ≫ dagger a := by
  let := endAlgebra (F.obj X)
  let φ := mapEndAlg F X
  let S : StarSubalgebra ℂ (End (F.obj X)) := {
    φ.range with
    star_mem' := by
      rintro _ ⟨a, rfl⟩
      exact ⟨End.of (dagger a.asHom), End.ext (adj a.asHom)⟩ }
  let : IsClosed (S : Set (End (F.obj X))) := by
    let := homNormedAddCommGroup (F.obj X) (F.obj X)
    let := homNormedSpace (F.obj X) (F.obj X)
    let i : End (F.obj X) ≃ₗᵢ[ℂ] (F.obj X ⟶ F.obj X) := ⟨End.linearEquiv, fun _ => rfl⟩
    have eq : (S : Set (End (F.obj X))) =
        i ⁻¹' Set.range (fun f : X ⟶ X => F.map f) := by
      ext t
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a.asHom,rfl⟩
      · rintro ⟨a,ha⟩
        exact ⟨End.of a, End.ext ha⟩
    rw [eq]
    exact (closed X X).preimage i.continuous
  let := CStarAlgebra.spectralOrder (End (F.obj X))
  let := CStarAlgebra.spectralOrderedRing (End (F.obj X))
  let := CStarAlgebra.spectralOrder S
  let := CStarAlgebra.spectralOrderedRing S
  let a : S := φ.rangeRestrict (End.of (f ≫ dagger f))
  obtain ⟨g, hg⟩ := comp_dagger_positive (F.map f)
  have h : (0 : End (F.obj X)) ≤ a.val := by
    have eq : a.val = star (End.of g) * End.of g := End.ext (by
      change F.map (f ≫ dagger f) = g ≫ dagger g
      rw [F.map_comp, adj, hg])
    rw [eq]
    exact star_mul_self_nonneg _
  have pos := (NonUnitalStarAlgHom.map_le_map_iff S.subtype Subtype.val_injective (x := 0) (y := a)).mp
    (by simpa only [map_zero, StarSubalgebra.subtype_apply] using h)
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos
  obtain ⟨t, ht⟩ := b.property
  refine ⟨t.asHom, F.map_injective ?_⟩
  have eq := congrArg (fun z : S => z.val) hb
  change a.val = star b.val * b.val at eq
  rw [← ht] at eq
  exact (congrArg End.asHom eq).trans (by change F.map t.asHom ≫ dagger (F.map t.asHom) = _; rw [F.map_comp, adj])

/-- The induced Banach norm on `Hom(X,Y)` is `‖f‖ = ‖F(f)‖`. -/
@[instance_reducible] def ofClosedHomImages : CStarCategory B := by
  let n (X Y : B) : Norm (X ⟶ Y) := ⟨fun f => norm (F.map f)⟩
  let core (X Y : B) : letI := n X Y; NormedSpace.Core ℂ (X ⟶ Y) := by
    let := n X Y
    let := homNormedAddCommGroup (F.obj X) (F.obj Y)
    let := homNormedSpace (F.obj X) (F.obj Y)
    exact {
      norm_nonneg f := norm_nonneg (F.map f)
      norm_smul r f := by change ‖F.map (r • f)‖ = _; rw [F.map_smul, norm_smul]; rfl
      norm_triangle f g := by change ‖F.map (f + g)‖ ≤ _; rw [F.map_add]; exact norm_add_le _ _
      norm_eq_zero_iff f := (norm_eq_zero (a := F.map f)).trans F.map_eq_zero_iff }
  exact {
    toDaggerCategory := inferInstance
    dagger_add f g := F.map_injective (by rw [adj, F.map_add, dagger_add, F.map_add, adj, adj])
    dagger_smul r f := F.map_injective (by rw [adj, F.map_smul, dagger_smul, F.map_smul, adj])
    homNorm := n
    normCore := core
    complete X Y := by
      let := n X Y
      let := NormedAddCommGroup.ofCore (core X Y)
      let := homNormedAddCommGroup (F.obj X) (F.obj Y)
      let := complete (F.obj X) (F.obj Y)
      have hi := AddMonoidHomClass.isometry_of_norm
        (F.mapAddHom (X := X) (Y := Y)) (fun _ => rfl)
      exact hi.isUniformInducing.completeSpace (closed X Y).isComplete
    norm_comp_le f g := by change norm (F.map (f ≫ g)) ≤ _; rw [F.map_comp]; exact norm_comp_le _ _
    norm_comp_dagger f := by change norm (F.map (f ≫ dagger f)) = _; rw [F.map_comp, adj]; exact norm_comp_dagger _
    comp_dagger_positive := comp_dagger_positive_of_closed F adj closed }

omit adj closed [DaggerCategory B] [F.Linear ℂ] [F.Faithful] in
/-- Conversely, an isometry on complete Hom spaces always has closed images. -/
theorem closedHomImages_of_isometric [CStarCategory B]
    (h : ∀ {X Y : B} (f : X ⟶ Y), norm (F.map f) = norm f) : ClosedHomImages F := by
  intro X Y
  let := homNormedAddCommGroup X Y
  let := homNormedAddCommGroup (F.obj X) (F.obj Y)
  let := complete X Y
  have hi := AddMonoidHomClass.isometry_of_norm (F.mapAddHom (X := X) (Y := Y)) (fun f => h f)
  exact hi.isUniformInducing.isComplete_range.isClosed

omit closed in
/-- A faithful linear dagger functor induces a complete C*-norm on its
source precisely when every morphism space has closed image. -/
theorem closedHomImages_iff :
    ClosedHomImages F ↔ ∃ S : CStarCategory B, S.toDaggerCategory = (inferInstance : DaggerCategory B) ∧
      ∀ {X Y : B} (f : X ⟶ Y), norm (F.map f) = (S.homNorm X Y).norm f := by
  constructor
  · exact fun h => ⟨ofClosedHomImages F adj h, rfl, fun _ => rfl⟩
  · rintro ⟨S, _, h⟩
    exact closedHomImages_of_isometric F h

omit closed in
theorem comp_dagger_positive_of_faithful [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
    {X Y : B} (f : X ⟶ Y) : ∃ a : X ⟶ X, f ≫ dagger f = a ≫ dagger a :=
  comp_dagger_positive_of_closed F adj (closedHomImages_of_finite F) f

/-- Pull back the norm along a faithful dagger functor with finite-dimensional source Homs. -/
@[instance_reducible] def ofFaithful [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)] :
    CStarCategory B :=
  ofClosedHomImages F adj (closedHomImages_of_finite F)

end CatLib.CStarCategory
