/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The tensor product of the matrix model `CatLib.FusionCategory.FusionMat.Monoidal` is bilinear on morphisms.
-/
public import CatLib.FusionCategory.Matrix.Monoidal

@[expose] public section
universe u v

open CategoryTheory

namespace FusionMat

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
  (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)] (F G : S → S → S → S → S → S → k) (e : S)

/-- The tensor product of the matrix model is additive in each variable. -/
theorem monoidalPreadditiveB (h : Coherent N F G e) :
    @MonoidalPreadditive (Obj k S) _ _ (monoidalCategory N F G e h) :=
  letI := monoidalCategory N F G e h
  { whiskerLeft_zero := tensorHom_zero_right N _
    zero_whiskerRight := tensorHom_zero_left N _
    whiskerLeft_add := fun f g => tensorHom_add_right N _ f g
    add_whiskerRight := fun f g => tensorHom_add_left N f g _ }

/-- The tensor product of the matrix model is linear in each variable. -/
theorem monoidalLinear (h : Coherent N F G e) :
    @MonoidalLinear k _ (Obj k S) _ _ _ (monoidalCategory N F G e h)
      (monoidalPreadditiveB N F G e h) :=
  letI := monoidalCategory N F G e h
  letI := monoidalPreadditiveB N F G e h
  { whiskerLeft_smul := fun X {_ _} r f => tensorHom_smul_right N r (𝟙 X) f
    smul_whiskerRight := fun r {_ _} f X => tensorHom_smul_left N r f (𝟙 X) }

end FusionMat
