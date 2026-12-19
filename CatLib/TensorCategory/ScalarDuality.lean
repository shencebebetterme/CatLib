/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:39:43 +08:00
-/
module

public import CatLib.TensorCategory.ScalarPairing
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Scalar duality for rigid finite abelian categories -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Classical CategoryTheory.Prod
set_option maxHeartbeats 650000
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
set_option backward.isDefEq.respectTransparency false

/-- Transpose the right input in a map to the unit. -/
def transpose (Z b : C) : (b ⟶ Z) ≃ₗ[k] (b ⊗ (ᘁZ : C) ⟶ 𝟙_ C) :=
  LinearEquiv.ofBijective
    { toFun := fun (f : b ⟶ Z) => f ▷ (ᘁZ : C) ≫ ε_ (ᘁZ : C) Z
      map_add' := by intro f g; simp [Preadditive.add_comp]
      map_smul' := by intro r f; simp }
    (perfectEvaluation (HasLeftDual.exact (Y := Z)) b)

/-- A dualized representable is scalar pairing with a left dual. -/
def scalarIso (Z : C) : (scalar k C).obj (ᘁZ) ≅ probe k Z :=
  NatIso.ofComponents (fun b => (transpose k Z b).dualMap.toModuleIso) (by
    intro b c f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro g
    change (show Module.Dual k (b ⊗ (ᘁZ : C) ⟶ 𝟙_ C) from φ)
      (f ▷ (ᘁZ : C) ≫ g ▷ (ᘁZ : C) ≫ ε_ (ᘁZ : C) Z) =
        (show Module.Dual k (b ⊗ (ᘁZ : C) ⟶ 𝟙_ C) from φ) ((f ≫ g) ▷ (ᘁZ : C) ≫ ε_ (ᘁZ : C) Z)
    rw [comp_whiskerRight,Category.assoc])

theorem scalar_right (X : C) :
    rightExactLinear k C (ModuleCat.{v} k) ((scalar k C).obj X) :=
  rightExactLinear_comp k _ (F := tensorRight X)
    ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight X)),inferInstance⟩
    (probe_exact (𝟙_ C))

theorem scalar_left (b : C) :
    rightExactLinear k C (ModuleCat.{v} k) (tensorLeft b ⋙ probe k (𝟙_ C)) :=
  rightExactLinear_comp k _ (F := tensorLeft b)
    ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft b)),inferInstance⟩
    (probe_exact (𝟙_ C))

variable [FiniteAbelianCategory k C]

/-- Realize a finite-dimensional right exact linear functor by tensoring
against a single object and testing against the unit. -/
theorem scalar_exists (F : C ⥤ ModuleCat.{v} k)
    (ex : rightExactLinear k C (ModuleCat.{v} k) F) (fin : ∀ b, Module.Finite k (F.obj b)) :
    ∃ X : C, Nonempty ((scalar k C).obj X ≅ F) := by
  obtain ⟨Z,⟨e⟩⟩ := represent (k := k) (C := C) ⟨⟨F,ex⟩,fin⟩
  exact ⟨ᘁZ,⟨scalarIso k Z ≪≫ e.symm⟩⟩
end CatLib.FiniteVectorDual
