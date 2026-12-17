/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:28 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.FormImage
public import CatLib.CategoryTheory.Linear.CompletedMonoidalIso
public import CatLib.CategoryTheory.Linear.BraidedFunctorClasses

/-! # Orthogonal and symplectic interpolation categories

One parameter controls the circle value and a second parameter
controls the symmetry of the isomorphism to the dual. In particular
the symplectic convention uses circle value t with a skew pairing,
so the categorical dimension is t in both cases.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Idempotents Limits AdditiveEnvelope
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe v
variable {k : Type v} [CommRing k] {t s : k}

/-- The additive idempotent completion of the signed Brauer presentation. -/
abbrev SignedDeligne (t s : k) := Karoubi (Mat_ (Word t (some s)))

/-- Orthogonal interpolation, with symmetric pairing. -/
abbrev DeligneO (t : k) := SignedDeligne t 1

/-- Symplectic interpolation, with skew-symmetric pairing. -/
abbrev DeligneSp (t : k) := SignedDeligne t (-1)

/-- The generating object [1]. -/
def standard (t s : k) : SignedDeligne t s :=
  (inclusion _).obj (positive t (some s))

variable {D : Type (v+1)} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [SymmetricCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [HasFiniteBiproducts D] [IsIdempotentComplete D]

namespace SignedForm
variable (P : SignedForm t s D)

/-- Evaluation on oriented words, including the chosen form. -/
def evaluateWords : Word t (some s) ⥤ D :=
  evaluate P.X P.Y (σ := some s) (fun _ => P.self) P.dimension (fun _ => P.symmetry)

instance : P.evaluateWords.Additive := by unfold evaluateWords; infer_instance
instance : P.evaluateWords.Linear k := by unfold evaluateWords; infer_instance
instance : P.evaluateWords.Braided := by unfold evaluateWords; infer_instance

omit [HasFiniteBiproducts D] [IsIdempotentComplete D] in
theorem evaluate_isometry :
    ((universalForm t s).map P.evaluateWords).Isometry P (Iso.refl P.X) := by
  rw [Isometry, map_bilinear]
  change (𝟙 P.X ⊗ₘ 𝟙 P.X) ≫ P.bilinear = 𝟙 _ ≫
    ((P.self.hom ⊗ₘ 𝟙 P.X) ≫ ε_ P.X P.Y) ≫ 𝟙 _
  simp [bilinear]

/-- The completed evaluation. -/
def realize : SignedDeligne t s ⥤ D := complete P.evaluateWords

instance : P.realize.Additive := by unfold realize; infer_instance
instance : P.realize.Linear k := by unfold realize; infer_instance
instance : P.realize.Braided := completeBraided P.evaluateWords

/-- Restriction of completed evaluation to tensor words. -/
def restriction : inclusion _ ⋙ P.realize ≅ P.evaluateWords :=
  completeMonoidalIso P.evaluateWords

instance : P.restriction.hom.IsMonoidal := completeMonoidalIso_monoidal P.evaluateWords

/-- The image of [1] is isometric to the given object with its form. -/
theorem realize_isometry :
    (isometry t s D).r ((universalForm t s).map (inclusion _ ⋙ P.realize)) P := by
  have h : (isometry t s D).r ((universalForm t s).map P.evaluateWords) P :=
    ⟨Iso.refl P.X, P.evaluate_isometry⟩
  exact (isometry t s D).trans (b := (universalForm t s).map P.evaluateWords)
    ⟨P.restriction.app _, (universalForm t s).map_isometry P.restriction⟩ h

end SignedForm
end CatLib.OrientedBrauer
