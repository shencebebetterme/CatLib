/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
A multifusion category whose Drinfeld centre has regular morphisms is separable.
-/
public import CatLib.TensorCategory.Center.Fusion.Laws
public import CatLib.TensorCategory.Separable

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# Separability from regularity of the Drinfeld centre

A morphism `φ` is (von Neumann) regular when `φ ≫ ψ ≫ φ = φ` for some `ψ` in the opposite
direction. A multifusion category over a perfect field is a separable tensor category as soon
as every morphism of its Drinfeld centre is regular in the centre
(`CatLib.AdmitsMultifusion.isSeparable_of_regular_center`): the centre is a linear category
with split idempotents and finite-dimensional morphism spaces, and such a category with
regular morphisms is semisimple.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents

universe w v u

namespace CatLib.TensorCategory

/-- A multifusion category over a perfect field is a separable tensor category if every
morphism `φ` of its Drinfeld centre is von Neumann regular in the centre, `φ ≫ ψ ≫ φ = φ` for
some morphism `ψ` of the centre: the centre is then semisimple. -/
theorem _root_.CatLib.AdmitsMultifusion.isSeparable_of_regular_center {k : Type w} [Field k] [PerfectField k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : AdmitsMultifusion k C)
    (hreg : ∀ {X Y : Center C} (φ : X ⟶ Y), ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ) :
    IsSeparable k C := by
  have hadd : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  have hlin : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
  obtain ⟨ab, -⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have : IsIdempotentComplete C := isIdempotentComplete_of_abelian C
  have : IsIdempotentComplete (Center C) := CenterRetract.isIdempotentComplete
  exact ⟨inferInstance, h, hadd, Center.instPreadditive_catLib, Center.instLinear_catLib k,
    Center.isInherited k C,
    SemisimpleAbelian.isSemisimple_of_regular k hreg
      (fun X => Center.finite_hom (AdmitsLocallyFinite.finite_hom (k := k)) X X)⟩

end CatLib.TensorCategory
