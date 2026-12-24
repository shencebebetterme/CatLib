/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:40:21 +08:00
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Unique division on derived Hom groups

If multiplication by `n` is invertible on an abelian category, the
endomorphism `n • 𝟙 K` is invertible in every degree of every complex
`K`. Localize and compose with this endomorphism to divide arbitrary
derived morphisms, including morphisms represented by roofs.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Category Limits Preadditive DerivedCategory

section
variable {C : Type*} [Category* C] [Preadditive C] {n : ℕ}

/-- Surjectivity of multiplication by `n` on endomorphisms makes
`n • 𝟙 X` an isomorphism. -/
theorem isIso_nsmul_id (X : C)
    (h : Function.Surjective (fun f : X ⟶ X => n • f)) : IsIso (n • 𝟙 X) := by
  obtain ⟨g, hg⟩ := h (𝟙 X)
  exact ⟨g, by rw [nsmul_comp, id_comp]; exact hg, by rw [comp_nsmul, comp_id]; exact hg⟩

/-- Precomposition by the isomorphism `n • 𝟙 X` gives unique division
on every Hom group with source `X`. -/
theorem bijective_nsmul_of_isIso (n : ℕ) (X Y : C) [IsIso (n • 𝟙 X)] :
    Function.Bijective (fun f : X ⟶ Y => n • f) := by
  constructor
  · intro f g h
    apply (cancel_epi (n • 𝟙 X)).mp
    rw [nsmul_comp, nsmul_comp, id_comp, id_comp]
    exact h
  · intro f
    refine ⟨inv (n • 𝟙 X) ≫ f, ?_⟩
    simpa only [nsmul_comp, id_comp] using IsIso.hom_inv_id_assoc (n • 𝟙 X) f

end

universe w
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
  (n : ℕ) (div : ∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => n • f))
include div

/-- Unique division by `n` in `C` gives an invertible endomorphism
`n • 𝟙 X` of every derived object, independently of any bounds. -/
theorem derived_isIso_nsmul_id (X : DerivedCategory C) : IsIso (n • 𝟙 X) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  have hK : IsIso (n • 𝟙 K) := by
    have h (i : ℤ) : IsIso ((n • 𝟙 K).f i) := by
      change IsIso ((HomologicalComplex.eval C (.up ℤ) i).map (n • 𝟙 K))
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      exact isIso_nsmul_id _ (div _ _).surjective
    exact HomologicalComplex.Hom.isIso_of_components _
  have h : e.inv ≫ Q.map (n • 𝟙 K) ≫ e.hom = n • 𝟙 X := by
    rw [Functor.map_nsmul, Q.map_id, nsmul_comp, id_comp, comp_nsmul, e.inv_hom_id]
  rw [← h]
  infer_instance

/-- In particular the order of a finite group stays invertible in
the bounded derived category. -/
theorem bounded_bijective_nsmul (X Y : Bounded C) :
    Function.Bijective (fun f : X ⟶ Y => n • f) := by
  have h : IsIso (Bounded.ι.map (n • 𝟙 X)) := by
    rw [Functor.map_nsmul, Bounded.ι.map_id]
    exact derived_isIso_nsmul_id n div X.obj
  have := isIso_of_reflects_iso (n • 𝟙 X) Bounded.ι
  exact bijective_nsmul_of_isIso _ _ _

end CatLib
