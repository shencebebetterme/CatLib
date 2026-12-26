/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, TensorCat.Modular.
-/
module
public import CatLib.TensorCategory.Modular
public import CatLib.TensorCategory.Ribbon.Properties

@[expose] public section
open CatLib
/-! # Pre-modular and modular categories -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The T-matrix: the diagonal matrix indexed by the isomorphism classes of simple objects
whose entry at the class of `X` is the inverse `θ_X⁻¹` of the twist scalar.

Convention: the diagonal entries are the inverses of the twist scalars, as in EGNO Section 8.16; other sources put `θ_X` itself. The source's hypotheses, a fusion category with a ribbon structure `θ`, are dropped; an entry is the default `0` when `θ_X` is not a unique scalar multiple of the identity.

See more: egno-tensor-categories p.248 -/
noncomputable def tMatrix [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) :
    Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.diagonal fun a => (twistScalar k θ a.rep)⁻¹

end CatLib.TensorCategory
