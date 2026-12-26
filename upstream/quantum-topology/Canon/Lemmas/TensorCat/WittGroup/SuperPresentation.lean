/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The local modules over the diagonal boson of a braided Deligne product.
-/
public import Canon.Lemmas.CategoryTheory.ConstMonoidal
public import Canon.Lemmas.Semisimple.FullImage
public import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
public import Canon.Lemmas.TensorCat.CyclicAlgebraComm
public import Canon.Lemmas.TensorCat.CyclicAlgebraSeparable
public import Canon.Lemmas.TensorCat.FPdimCatEquivalence
public import Canon.Lemmas.TensorCat.InvertibleSimple
public import Canon.Lemmas.TensorCat.LocalModule.BosonFusion
public import Canon.Lemmas.TensorCat.VecG.SuperLine
public import Canon.TensorCat.SuperTensorProduct
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.NumberTheory.Niven

@[expose] public section
/-! # Local modules over `𝟙 ⊕ (x ⊠ y)` -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory groupCohomology MonObj
open Functor.LaxMonoidal

universe w v u₁ u₂ u₃ u

namespace TensorCat

section SuperVec

variable (k : Type v) [Field k]

/-- The super vector spaces over a field form a fusion category. -/
theorem SuperVec.isFusion : IsFusion k (SuperVec k).1 :=
  VecG.isFusion

/-- The tensor square of the odd line of super vector spaces is the unit object. -/
theorem SuperVec.nonempty_fermionLine_tensor_iso_unit :
    Nonempty (SuperVec.fermionLine k ⊗ SuperVec.fermionLine k ≅ 𝟙_ (SuperVec k).1) := by
  obtain ⟨t⟩ := VecG.nonempty_single_tensor_single_iso (k := k)
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd (1 : ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))
  exact ⟨t⟩

variable {D : Type u₁} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (e : (SuperVec k).1 ⥤ D)

end SuperVec

end TensorCat
