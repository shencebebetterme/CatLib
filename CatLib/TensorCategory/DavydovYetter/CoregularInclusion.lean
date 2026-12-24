/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:05:03 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Adjunction
public import CatLib.TensorCategory.DavydovYetter.CoefficientMaps
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The inclusion into coregular cochains

GHS Remark 4.14, for a tensor functor with a right adjoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable [MonoidalCategory C] [F.Monoidal] [RigidCategory C] {R : D ⥤ C}
  (a : F ⊣ R)
local notation "J" => 𝟙_ (RelativeCenter F)
local notation "I" => 𝟙_ (RelativeCenter (𝟭 C))
local notation "S" => centralPush F
local notation "V" => coregular a

/-- The map from the unit to the coregular coefficient, as a central morphism. -/
def coregularUnit : I ⟶ V :=
  (pushAdjunction a).homEquiv (I) (J) (pushUnit F).hom

theorem coregularUnit_f :
    (coregularUnit a).f = a.homEquiv _ _ (pushUnit F).hom.f :=
  pushAdjunction_apply _ _

instance [F.Faithful] : Mono (coregularUnit a) where
  right_cancellation {X} f g h := by
    have d := congrArg (fun t : X ⟶ V => t.f) h
    change f.f ≫ (coregularUnit a).f = g.f ≫ (coregularUnit a).f at d
    erw [coregularUnit_f, ← a.homEquiv_naturality_left, ← a.homEquiv_naturality_left] at d
    apply RelativeCenter.Hom.ext
    apply F.map_injective
    have : IsIso (pushUnit F).hom.f := inferInstanceAs
      (IsIso ((RelativeCenter.forget F).map (pushUnit F).hom))
    apply (cancel_mono (pushUnit F).hom.f).mp
    exact (a.homEquiv _ _).injective d

variable (k : Type*) [CommRing k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] (q : HopfDouble.Relative (𝟭 C))

/-- Apply the unit inclusion in the second coefficient in all degrees. -/
def coregularInclusion : complex k q I I ⟶ complex k q I (V) :=
  (complexFunctor k q).map (X := (Opposite.op (I), I)) (Y := (Opposite.op (I), V))
    (𝟙 _, coregularUnit a)

theorem coregularInclusion_comparison (n : ℕ) (f : source q n I ⟶ I) :
    (coregularInclusion a k q).f n (comparison k q n (I) (I) f) =
      comparison k q n (I) (V) (f ≫ coregularUnit a) := by
  refine (complexFunctor_map k q (Opposite.op (I), I) (Opposite.op (I), V)
    (𝟙 _, coregularUnit a) n (comparison k q n (I) (I) f)).trans ?_
  change comparison k q n (I) (V)
    ((CatLib.Bar.power (comonad q).toFunctor (n+1)).map (𝟙 (I)) ≫
      (comparison k q n (I) (I)).symm (comparison k q n (I) (I) f) ≫ coregularUnit a) = _
  rw [CategoryTheory.Functor.map_id, id_comp, LinearEquiv.symm_apply_apply]

/-- The induced map on complexes is degreewise injective for a faithful tensor functor. -/
theorem coregularInclusion_injective [F.Faithful] (n : ℕ) :
    Function.Injective (fun t : term k (I) (I) n => (coregularInclusion a k q).f n t) := by
  intro x y
  obtain ⟨f, rfl⟩ := (comparison k q n (I) (I)).surjective x
  obtain ⟨g, rfl⟩ := (comparison k q n (I) (I)).surjective y
  dsimp only
  rw [coregularInclusion_comparison, coregularInclusion_comparison]
  intro h
  rw [(cancel_mono (coregularUnit a)).mp ((comparison k q n (I) (V)).injective h)]

theorem coregularInclusion_apply (n : ℕ) (t : term k (I) (I) n) :
    ((coregularInclusion a k q).f n t).val = post (coregularUnit a).f t.val := by
  obtain ⟨f, rfl⟩ := (comparison k q n (I) (I)).surjective t
  rw [coregularInclusion_comparison, comparison_apply, comparison_apply, read_post]

variable [RightRigidCategory D] [Preadditive D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] [F.Additive] [F.Linear k] (p : HopfDouble.Relative F)

/-- The induced map of Davydov–Yetter complexes. -/
def fiberInclusion : complex k q I I ⟶ complex k p J J :=
  coregularInclusion a k q ≫ (coregularIso k a p q).inv

theorem fiberInclusion_injective [F.Faithful] (n : ℕ) :
    Function.Injective (fun t : term k (I) (I) n => (fiberInclusion a k q p).f n t) := by
  let j := (HomologicalComplex.eval _ _ n).mapIso (coregularIso k a p q)
  intro x y h
  apply coregularInclusion_injective a k q n
  apply j.toLinearEquiv.symm.injective
  exact h

end CatLib.DavydovYetter.Bar
