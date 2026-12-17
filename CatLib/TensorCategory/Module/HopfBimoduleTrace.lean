/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:23:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleInjective
public import CatLib.TensorCategory.Module.HopfBimoduleExterior
public import CatLib.TensorCategory.Pivotal.Basic
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # The trace criterion for semisimplicity (EGNO 7.18.9)

A nonzero trace makes the tensor unit a retract of `A ⊗ Aᘁ`. Thus
projectivity of `X ⊗ A` implies projectivity of `X`. Apply this to
`X = P₀ ⊠ 1` and detect projectivity in the second variable.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

open scoped TensorProduct CategoryTheory.Prod

/-- Cancel a tensor factor carrying a morphism with nonzero left trace. -/
theorem projective_of_tensor_of_trace {A : E} (X : E) [Projective (X ⊗ A)]
    (f : A ⟶ (Aᘁ : E)ᘁ) (hf : leftQuantumTrace f ≠ 0) : Projective X := by
  have := RingCategory.simpleUnit (C := E) k
  let i := η_ A (Aᘁ : E)
  let p := f ▷ (Aᘁ : E) ≫ ε_ (Aᘁ : E) ((Aᘁ : E)ᘁ : E)
  have nz : i ≫ p ≠ 0 := fun h => hf (End.ext h)
  have := isIso_of_hom_simple nz
  let r : Retract (𝟙_ E) (A ⊗ (Aᘁ : E)) :=
    ⟨i, p ≫ inv (i ≫ p), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have := projective_tensor_right (X ⊗ A) (Aᘁ : E)
  let : Projective ((tensorLeft X).obj (A ⊗ (Aᘁ : E))) :=
    Projective.of_iso (α_ X A (Aᘁ : E)) this
  exact Projective.of_iso (ρ_ X) (r.map (tensorLeft X)).projective

include h in
/-- EGNO 7.18.9. No semisimplicity or characteristic hypothesis is used.
For the exterior product the proof only uses the pure Hom formula and
preservation of epimorphisms in the second argument. -/
theorem semisimple_of_trace (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
    (hom : ∀ P Q X Y : C, ((P ⟶ Q) ⊗[k] (X ⟶ Y)) ≃ₗ[k] (J.obj (P, X) ⟶ J.obj (Q, Y)))
    (hom_tmul : ∀ (P Q X Y : C) (f : P ⟶ Q) (g : X ⟶ Y),
      hom P Q X Y (f ⊗ₜ[k] g) = J.map (f ×ₘ g))
    (epi : ∀ (P X Y : C) (g : X ⟶ Y) [Epi g], Epi (J.map (𝟙 P ×ₘ g)))
    (f : H (𝟙_ C) ⟶ ((H (𝟙_ C))ᘁ : E)ᘁ) (hf : leftQuantumTrace f ≠ 0) :
    ∀ X : C, IsFiniteSemisimple X := by
  have := RingCategory.simpleUnit (C := C) k
  obtain ⟨P, p, hp⟩ := FiniteAbelianCategory.exists_cover (k := k) (𝟙_ C)
  have := hp.projective
  have := projective_freeLeft h J e P
  have := projective_of_tensor_of_trace (J.obj (P, 𝟙_ C)) f hf
  exact (projective_unit_iff_semisimple k).mp
    (projective_of_exterior k J hom hom_tmul epi P _ (hp.indecomposable k).1)

end CatLib.HopfBimodule
