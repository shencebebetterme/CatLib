/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:56:51 +08:00
-/
module

public import CatLib.Models.RepS3.BraidedForm
public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.FSymbol.Braided
public import CatLib.FusionCategory.Matrix.Braiding
public import CatLib.TensorCategory.Braided.Fusion

/-! # Fusion categories for the S₃ pentagon and hexagon solutions

The matrix model constructs all three tensor products on the same
semisimple category. Rigidity follows from the two vacuum coefficients
on each diagonal triple. All three braidings live on the tensor product
at the trivial cube root.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory MonoidalCategory FSymbol Symbols
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- The untwisted phase. -/
def trivial : Phase := ⟨1,one_pow _⟩

/-- Finite sums of the three simple objects with associator specified by z. -/
def TensorModel (_z : Phase) := FusionMat.Obj ℂ (Fin 3)

namespace TensorModel
variable (z : Phase)

instance category : Category.{0} (TensorModel z) := FusionMat.category

section
local instance : Preadditive (TensorModel z) := FusionMat.preadditive
local instance : Linear ℂ (TensorModel z) := FusionMat.linear
local instance : MonoidalCategory (TensorModel z) :=
  FusionMat.monoidalCategory _ _ _ _ (coherent z.property)
local instance : MonoidalPreadditive (TensorModel z) :=
  FusionMat.monoidalPreadditiveB _ _ _ _ (coherent z.property)
local instance : MonoidalLinear ℂ (TensorModel z) :=
  FusionMat.monoidalLinear _ _ _ _ (coherent z.property)
local instance : Limits.HasFiniteBiproducts (TensorModel z) := FusionMat.hasFiniteBiproducts

theorem rigid : Nonempty (RigidCategory (TensorModel z)) := by
  let P : Realization ℂ (TensorModel z) N := FusionMat.realization (coherent z.property)
  have eq : P.fSymbol = symbol z := FusionMat.realization_fSymbol (coherent z.property)
  have inv : IsInverse N P.fSymbol (inverse z) := eq.symm ▸ isInverse z.property
  have u : P.IsUnital 0 (Iso.refl _) := FusionMat.realization_isUnital (coherent z.property)
  have g : P.Generates := FusionMat.realization_generates (coherent z.property)
  refine P.nonempty_rigidCategory u g id Function.surjective_id (fun x => if x = 2 then 2 else 1)
    ?_ ?_
  · intro s
    rw [eq]
    fin_cases s <;> norm_num [symbol,numerator,plane,Orthogonal.paths,Orthogonal.allows,Term.eval]
  · intro s
    change _ * P.fSymbolInv s s s s 0 0 = _
    have d : N s s 0 := (show ∀ s, N s s 0 by decide) s
    rw [P.fSymbol_isInverse.eq_of_isInverse inv d ((unit_left s s).mpr rfl)
      d ((unit_right s s).mpr rfl)]
    fin_cases s <;>
      norm_num [inverse, numerator, plane, Orthogonal.paths, Orthogonal.allows, Term.bar, Term.eval]

instance fusion : FusionCategory ℂ (TensorModel z) := by
  let P : Realization ℂ (TensorModel z) N := FusionMat.realization (coherent z.property)
  letI := P.isFusion (Iso.refl _) (FusionMat.realization_generates (coherent z.property)) (rigid z)
  letI := AdmitsMultitensor.rigidCategory ℂ (TensorModel z)
  exact AdmitsFusion.withDuals ℂ (TensorModel z)

end

/-- The distinguished trivalent bases of the model. -/
def basis : Realization ℂ (TensorModel z) N := FusionMat.realization (coherent z.property)

theorem generates : (basis z).Generates := FusionMat.realization_generates (coherent z.property)
theorem unital : (basis z).IsUnital 0 (Iso.refl _) :=
  FusionMat.realization_isUnital (coherent z.property)
theorem associator : (basis z).fSymbol = symbol z :=
  FusionMat.realization_fSymbol (coherent z.property)

end TensorModel

/-- An actual braiding on the untwisted tensor model. -/
@[instance_reducible] def braiding (r : Phase) : BraidedCategory (TensorModel trivial) :=
  FusionMat.braidedCategory (coherent trivial.property) RepS3.symm (inverse_exchange r.property)
    (hexagon r.property) (hexagon (square r.property))

/-- The untwisted category equipped with a chosen exchange phase. -/
def BraidedModel (_r : Phase) := TensorModel trivial

namespace BraidedModel
variable (r : Phase)

instance category : Category.{0} (BraidedModel r) := TensorModel.category trivial
instance fusion : BraidedFusionCategory ℂ (BraidedModel r) where
  toFusionCategory := TensorModel.fusion trivial
  braided := braiding r

def basis : Realization ℂ (BraidedModel r) N := TensorModel.basis trivial

theorem generates : (basis r).Generates := TensorModel.generates trivial
theorem unital : (basis r).IsUnital 0 (Iso.refl _) := TensorModel.unital trivial
theorem associator : (basis r).fSymbol = symbol 1 := TensorModel.associator trivial

theorem crossings : (basis r).rSymbol = exchange r := by
  funext a b c
  by_cases h : N a b c
  · have e : (basis r).v a b c ≫ (β_ _ _).hom = exchange r a b c • (basis r).v b a c :=
      FusionMat.vec_braidHom (k := ℂ) RepS3.symm (exchange r) a b c
    rw [Realization.rSymbol, ← Category.assoc, e, Linear.smul_comp,
      (basis r).v_w _ _ _ (RepS3.symm a b c h), (basis r).coeff_smul,
      (basis r).coeff_id, mul_one]
  · rw [(basis r).rSymbol_eq_zero h, supported_exchange _ _ _ _ h]

end BraidedModel
end CatLib.RepS3
