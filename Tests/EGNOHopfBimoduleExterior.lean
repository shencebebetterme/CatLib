/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:22:02 +08:00
-/
import CatLib.TensorCategory.Module.HopfBimoduleExterior
import CatLib.TensorCategory.Basic

/-! The projective pure tensor in the proof of EGNO 7.18.9. -/

open CategoryTheory Limits MonoidalCategory CatLib
open scoped CategoryTheory.Prod TensorProduct

example (k : Type*) [Field k] {C E : Type*} [Category* C] [Category* E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k E] (J : C × C ⥤ E)
    (hom : ∀ (P Q X Y : C),
      ((P ⟶ Q) ⊗[k] (X ⟶ Y)) ≃ₗ[k] (J.obj (P, X) ⟶ J.obj (Q, Y)))
    (hom_tmul : ∀ (P Q X Y : C) (f : P ⟶ Q) (g : X ⟶ Y),
      hom P Q X Y (f ⊗ₜ[k] g) = J.map (f ×ₘ g))
    (epi : ∀ (P X Y : C) (g : X ⟶ Y) [Epi g], Epi (J.map (𝟙 P ×ₘ g)))
    (P : C) (hp : ¬ IsZero P) [Projective (J.obj (P, 𝟙_ C))] : Projective (𝟙_ C) :=
  HopfBimodule.projective_of_exterior k J hom hom_tmul epi P (𝟙_ C) hp

#print axioms CatLib.HopfBimodule.projective_of_exterior
