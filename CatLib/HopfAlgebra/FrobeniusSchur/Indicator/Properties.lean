/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, FrobeniusSchur.Indicator.
-/
module
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Monoidal.Linear
public import CatLib.TensorCategory.Pivotal.Chosen
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatLib.TensorCategory.TensorPower
public import CatLib.BraidGroup.Representation.Basic.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
open CatLib (tensorPowerObject tensorPowerShift tensorPowerSplit)
/-! # Frobenius–Schur indicators and the Frobenius–Schur exponent -/

universe w v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [RightRigidCategory C] [PivotalStructure C]

/-- Moving the first tensor factor of a morphism `f : 𝟙 ⟶ V ⊗ W` to the last place.  The result
is the composite
`𝟙 ⟶ Vᘁ ⊗ Vᘁᘁ ⟶ Vᘁ ⊗ V ⟶ W ⊗ V`
of the coevaluation of `Vᘁ`, the inverse of the pivotal isomorphism on the second factor, and, on
the first factor, the morphism `Vᘁ ⟶ W` that corresponds to `f` under duality:
`Vᘁ ≅ Vᘁ ⊗ 𝟙 ⟶ Vᘁ ⊗ (V ⊗ W) ≅ (Vᘁ ⊗ V) ⊗ W ⟶ 𝟙 ⊗ W ≅ W`, made of `f` and the evaluation
of `V`. -/
def rotate {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : 𝟙_ C ⟶ W ⊗ V :=
  η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (ChosenPivotal.pivotalIso V).inv ≫
    ((ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ f ≫ (α_ (Vᘁ : C) V W).inv ≫ ε_ V (Vᘁ : C) ▷ W ≫
      (λ_ W).hom) ▷ V

end Rotate

section Indicator

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalStructure C]

omit [Field k] [Linear k C] [MonoidalLinear k C] in
/-- `rotate` is additive. -/
theorem rotate_add {V W : C} (f g : 𝟙_ C ⟶ V ⊗ W) : rotate (f + g) = rotate f + rotate g := by
  simp [rotate]

/-- `rotate` commutes with multiplication by scalars. -/
theorem rotate_smul {V W : C} (a : k) (f : 𝟙_ C ⟶ V ⊗ W) : rotate (a • f) = a • rotate f := by
  simp [rotate]

/-- The rotation operator on `Hom(𝟙, V^{⊗n})`.  For `n + 1` it sends `f : 𝟙 ⟶ V ⊗ V^{⊗n}` to
`rotate f : 𝟙 ⟶ V^{⊗n} ⊗ V` followed by the reassociation `V^{⊗n} ⊗ V ≅ V ⊗ V^{⊗n}`; for `n = 0`
it is the identity of `Hom(𝟙, 𝟙)`. -/
def rotation (V : C) : (n : ℕ) → Module.End k (𝟙_ C ⟶ tensorPowerObject V n)
  | 0 => LinearMap.id
  | n + 1 =>
    { toFun := fun f => rotate f ≫ (tensorPowerShift V n).hom
      map_add' := fun (f g : 𝟙_ C ⟶ V ⊗ tensorPowerObject V n) =>
        (congrArg (fun h => h ≫ (tensorPowerShift V n).hom) (rotate_add f g)).trans
          (Preadditive.add_comp _ _ _ _ _ _)
      map_smul' := fun a (f : 𝟙_ C ⟶ V ⊗ tensorPowerObject V n) =>
        (congrArg (fun h => h ≫ (tensorPowerShift V n).hom) (rotate_smul k a f)).trans
          (Linear.smul_comp _ _ _ _ _ _) }

/-- The `n`-th Frobenius–Schur indicator `ν_n(V)` of an object `V` of a `k`-linear pivotal
category: the trace of the rotation operator on the `k`-module `Hom(𝟙, V^{⊗n})`.

See more: rowell-wang-math-tqc p.39
Convention: Ng and Schauenburg's definition for pivotal categories, which gives Rowell and Wang's formula on a modular category over `ℂ`; the first tensor factor moves to the last place, `ν_0(V)` is the trace of the identity of `Hom(𝟙, 𝟙)`, and a trace on a space of infinite dimension is `0`. -/
noncomputable def indicator (n : ℕ) (V : C) : k :=
  LinearMap.trace k (𝟙_ C ⟶ tensorPowerObject V n) (rotation k V n)

variable (C) in
/-- The Frobenius–Schur exponent of a `k`-linear pivotal category: the least positive integer
`N` such that `ν_N(V)` equals the dimension of `V`, as endomorphisms of the unit object, for
every simple object `V`.

See more: rowell-wang-math-tqc p.39
Convention: defined for every `k`-linear pivotal category, with the equation `ν_N(V) = dim V` read among the endomorphisms of the unit object, as `ν_N(V) • 𝟙 = dim V`, and asked of all simple objects `V`; the exponent is `0` when no positive integer has this property. -/
noncomputable def exponent : ℕ :=
  sInf {N : ℕ | 0 < N ∧
    ∀ V : C, Simple V → indicator k N V • 𝟙 (𝟙_ C) = ChosenPivotal.rightDim V}

end Indicator

end FrobeniusSchur
