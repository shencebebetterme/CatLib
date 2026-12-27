/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces over the complex numbers in the matrix model: the conjugate transpose,
cocycles with values of absolute value one, and the conjugate transpose of the braiding.
-/
public import CatLib.Models.GradedVec.Scalar.Basic.Properties
public import CatLib.Models.GradedVec.Scalar.Braided.Laws
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section
/-! # The conjugate transpose on `Vec_G^ω` over the complex numbers -/

universe v

open CategoryTheory MonoidalCategory

open scoped ComplexOrder

namespace CatLib.TensorCategory

namespace VecG

variable {G : Type v} [Group G]

section Adjoint

variable {ω : CatLib.associatorCocycles G ℂˣ}

/-- The adjoint of a morphism: the conjugate transpose of its matrix. -/
def adjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : Y ⟶ X :=
  ofMat (mat f).conjTranspose (by
    intro j i h
    rw [Matrix.conjTranspose_apply, mat_eq_zero f (Ne.symm h), star_zero])

theorem mat_adjoint_apply {X Y : VecG ℂ ω} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    mat (adjoint f) j i = star (mat f i j) := rfl

theorem adjoint_add {X Y : VecG ℂ ω} (f g : X ⟶ Y) :
    adjoint (f + g) = adjoint f + adjoint g :=
  mat_injective (Matrix.conjTranspose_add (mat f) (mat g))

theorem adjoint_smul {X Y : VecG ℂ ω} (c : ℂ) (f : X ⟶ Y) :
    adjoint (c • f) = starRingEnd ℂ c • adjoint f :=
  mat_injective (Matrix.conjTranspose_smul c (mat f))

theorem adjoint_comp {X Y Z : VecG ℂ ω} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f :=
  mat_injective (Matrix.conjTranspose_mul (mat f) (mat g))

theorem adjoint_adjoint {X Y : VecG ℂ ω} (f : X ⟶ Y) : adjoint (adjoint f) = f :=
  mat_injective (Matrix.conjTranspose_conjTranspose (mat f))

theorem adjoint_mono {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → ℂ) :
    adjoint (mono e he s) = mono e.symm he.symm (fun j => star (s (e.symm j))) := by
  apply hom_ext
  intro j i
  rw [mat_adjoint_apply, mat_mono_apply, mat_mono_apply]
  by_cases h : e i = j
  · subst h
    simp
  · have h' : e.symm j ≠ i := fun h' => h (by rw [← h', Equiv.apply_symm_apply])
    simp [h, h']

/-- The conjugate transpose is positive: `f† ≫ f = 0` only for `f = 0`. -/
theorem eq_zero_of_adjoint_comp_self {X Y : VecG ℂ ω} (f : X ⟶ Y)
    (h : adjoint f ≫ f = 0) : f = 0 := by
  apply mat_injective
  have h' : (mat f).conjTranspose * mat f = 0 := congrArg mat h
  exact Matrix.conjTranspose_mul_self_eq_zero.1 h'

theorem adjoint_tensorHom {W X Y Z : VecG ℂ ω} (f : W ⟶ X) (g : Y ⟶ Z) :
    adjoint (f ⊗ₘ g) = adjoint f ⊗ₘ adjoint g := by
  apply hom_ext
  intro p q
  rw [mat_adjoint_apply, mat_tensorHom, mat_tensorHom, mat_adjoint_apply, mat_adjoint_apply,
    star_mul']

end Adjoint

/-- A 3-cocycle with complex values of absolute value one. -/
class IsUnitaryCocycle (ω : CatLib.associatorCocycles G ℂˣ) : Prop where
  norm_eq_one : ∀ a b c : G, ‖(ω.1 a b c : ℂ)‖ = 1

theorem star_val_eq_inv {u : ℂˣ} (h : ‖(u : ℂ)‖ = 1) : star (u : ℂ) = ((u⁻¹ : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj h]
  rfl

theorem star_inv_val_eq {u : ℂˣ} (h : ‖(u : ℂ)‖ = 1) : star ((u⁻¹ : ℂˣ) : ℂ) = u := by
  rw [← star_val_eq_inv h, star_star]

instance isUnitaryCocycle_one : IsUnitaryCocycle (1 : CatLib.associatorCocycles G ℂˣ) where
  norm_eq_one _ _ _ := by
    change ‖((1 : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_one, norm_one]

section Unitary

variable {ω : CatLib.associatorCocycles G ℂˣ}

/-- A monomial change of basis is unitary if its entries have norm one. -/
theorem adjoint_monoIso {X Y : VecG ℂ ω} (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → ℂˣ) (hs : ∀ i, ‖(s i : ℂ)‖ = 1) :
    adjoint (monoIso e he s).hom = (monoIso e he s).inv := by
  rw [monoIso_hom, monoIso_inv, adjoint_mono]
  exact mono_congr (fun _ => rfl) fun _ => star_val_eq_inv (hs _)

/-- The associator of `Vec_G^ω` is unitary exactly when the values of `ω` have absolute
value one; this is the direction used for the unitary structure. -/
theorem adjoint_associator_hom [IsUnitaryCocycle ω] (X Y Z : VecG ℂ ω) :
    adjoint (α_ X Y Z).hom = (α_ X Y Z).inv := by
  exact adjoint_monoIso _ _ _ fun _ => IsUnitaryCocycle.norm_eq_one _ _ _

/-- The left unitor is unitary as soon as the values `ω 1 1 g` have absolute value one. -/
theorem adjoint_leftUnitor_hom_of_norm_eq_one (h : ∀ g : G, ‖(ω.1 1 1 g : ℂ)‖ = 1)
    (X : VecG ℂ ω) : adjoint (λ_ X).hom = (λ_ X).inv := by
  exact adjoint_monoIso _ _ _ fun i => by simp [h]

/-- The right unitor is unitary as soon as the values `ω g 1 1` have absolute value one. -/
theorem adjoint_rightUnitor_hom_of_norm_eq_one (h : ∀ g : G, ‖(ω.1 g 1 1 : ℂ)‖ = 1)
    (X : VecG ℂ ω) : adjoint (ρ_ X).hom = (ρ_ X).inv := by
  exact adjoint_monoIso _ _ _ fun _ => h _

/-- The left unitor of `Vec_G^ω` is unitary when the values of `ω` have absolute value
one. -/
theorem adjoint_leftUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    adjoint (λ_ X).hom = (λ_ X).inv :=
  adjoint_leftUnitor_hom_of_norm_eq_one (fun _ => IsUnitaryCocycle.norm_eq_one _ _ _) X

/-- The right unitor of `Vec_G^ω` is unitary when the values of `ω` have absolute value
one. -/
theorem adjoint_rightUnitor_hom [IsUnitaryCocycle ω] (X : VecG ℂ ω) :
    adjoint (ρ_ X).hom = (ρ_ X).inv :=
  adjoint_rightUnitor_hom_of_norm_eq_one (fun _ => IsUnitaryCocycle.norm_eq_one _ _ _) X

end Unitary

end VecG

end CatLib.TensorCategory

/-! ## The conjugate transpose of the braiding of `Vec_G^(ω,c)` -/

open CategoryTheory MonoidalCategory
