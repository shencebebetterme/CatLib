/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.TensorStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Images of tensor products in a multiring category -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
variable {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W)

include k in
/-- In a multiring category over `k`, tensoring two monomorphisms gives a
monomorphism. Each whiskering is mono by exactness in its tensor variable. -/
theorem MultiringCategory.mono_tensorHom [Mono f] [Mono g] : Mono (f ⊗ₘ g) := by
  have := Functor.preservesMonomorphisms_of_preserves_shortExact_left (tensorRight Z)
    (fun S hS ↦ ⟨(exact_right (k := k) Z S hS).exact, (exact_right (k := k) Z S hS).mono_f⟩)
  have := Functor.preservesMonomorphisms_of_preserves_shortExact_left (tensorLeft Y)
    (fun S hS ↦ ⟨(exact_left (k := k) Y S hS).exact, (exact_left (k := k) Y S hS).mono_f⟩)
  rw [tensorHom_def]
  change Mono ((tensorRight Z).map f ≫ (tensorLeft Y).map g)
  infer_instance

include k in
/-- Tensoring two epimorphisms gives an epimorphism by the same two exact functors. -/
theorem MultiringCategory.epi_tensorHom [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
  have := Functor.preservesEpimorphisms_of_preserves_shortExact_right (tensorRight Z)
    (fun S hS ↦ ⟨(exact_right (k := k) Z S hS).exact, (exact_right (k := k) Z S hS).epi_g⟩)
  have := Functor.preservesEpimorphisms_of_preserves_shortExact_right (tensorLeft Y)
    (fun S hS ↦ ⟨(exact_left (k := k) Y S hS).exact, (exact_left (k := k) Y S hS).epi_g⟩)
  rw [tensorHom_def]
  change Epi ((tensorRight Z).map f ≫ (tensorLeft Y).map g)
  infer_instance

/-- Proposition 4.2.8. Tensor the epi and mono from each image factorization.
Their composite is `f ⊗ₘ g`, so the tensor of the images has its universal property. -/
def imageTensorIso : image (f ⊗ₘ g) ≅ image f ⊗ image g := by
  have := MultiringCategory.epi_tensorHom k (factorThruImage f) (factorThruImage g)
  have := strongEpi_of_epi (factorThruImage f ⊗ₘ factorThruImage g)
  have := MultiringCategory.mono_tensorHom k (image.ι f) (image.ι g)
  exact (image.isoStrongEpiMono (f := f ⊗ₘ g) (factorThruImage f ⊗ₘ factorThruImage g)
    (image.ι f ⊗ₘ image.ι g) (by simp)).symm

/-- The image isomorphism identifies the inclusions into the original target. -/
@[reassoc (attr := simp)]
theorem imageTensorIso_hom_comp_ι :
    (imageTensorIso k f g).hom ≫ (image.ι f ⊗ₘ image.ι g) = image.ι (f ⊗ₘ g) := by
  simp [imageTensorIso]

end CatLib
