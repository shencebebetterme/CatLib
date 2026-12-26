/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon
public import CatLib.TensorCategory.SimpleClassDuality
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
open CatLib
/-! # Pre-modular and modular categories -/

universe w v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A braided monoidal `k`-linear category with duals and an automorphism `θ` of the identity
functor is pre-modular when it is a fusion category over `k` and `θ` is a ribbon structure.

See more: egno-tensor-categories p.241 -/
def IsPremodular (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  AdmitsFusion k C ∧ IsRibbon θ

/-- The twist of an object `X` as a scalar: the `a : k` with `θ_X = a • 𝟙 X`.

Convention: the source's `θ_X` is the case of a twist `θ` and a simple object `X` with `End X = k`; these hypotheses are dropped: the value is taken for every automorphism `θ` of the identity functor and every object, with the default `0` when `θ_X` is not a unique scalar multiple of the identity.

See more: egno-tensor-categories p.241 -/
noncomputable def twistScalar (θ : 𝟭 C ≅ 𝟭 C) (X : C) : k :=
  endScalar k (θ.hom.app X)

/-- The dimension of an object `X` with respect to `θ`, as an element of `k`: the scalar
`a` with `dim X = a • 𝟙`, where `dim X` is the trace of the identity of `X`, an
endomorphism of the unit object.

Convention: the source's dimension is the case of a ribbon structure `θ`, with the spherical structure `u ∘ θ`; the hypothesis on `θ` is dropped. The default is `0` when the dimension is not a unique scalar multiple of the identity of the unit object, which does not happen when `End 𝟙 = k`.

See more: egno-tensor-categories p.237 -/
noncomputable def ribbonScalarDim (θ : 𝟭 C ≅ 𝟭 C) (X : C) : k :=
  endScalar k (ribbonDim θ X)

/-- The sum `∑ d(X)^2` of the squares of the dimensions `CatLib.TensorCategory.ribbonScalarDim` of the
simple objects with respect to `θ`, one term for each isomorphism class, read on its chosen
representative; `0` when infinitely many classes contribute a non-zero term. -/
noncomputable def premodularDimAux (θ : 𝟭 C ≅ 𝟭 C) : k :=
  ∑ᶠ a : SimpleClass C, ribbonScalarDim k θ a.rep ^ 2

open Classical in
/-- The dimension of a pre-modular category, a braided fusion category with a ribbon structure
`θ`: the sum `∑ d(X)^2` of the squares of the dimensions of the simple objects, one for each
isomorphism class, the dimension of a class being read on its chosen representative.  The
dimension `d(X)` is `CatLib.TensorCategory.ribbonScalarDim`, the trace of the identity of `X` for the
spherical structure `u ∘ θ` of the ribbon structure.

Convention: the source works over `ℂ`, where endomorphisms of simple objects are scalars; where this fails the same sum is still taken, and the value is `0` when `θ` is not a ribbon structure on a fusion category. Both cases are outside the domain of the source; inside it the sum is finite.

See more: rowell-wang-math-tqc p.13 -/
noncomputable def premodularDim (θ : 𝟭 C ≅ 𝟭 C) : k :=
  if IsPremodular k θ then premodularDimAux k θ else 0

/-- The S-matrix: the square matrix indexed by the isomorphism classes of simple objects
with entries `s_{X,Y} = Tr(c_{Y,X} ∘ c_{X,Y})`, the trace with respect to `θ` of the double
braiding, read as an element of `k`.  The entry of two classes is computed on chosen
representatives.

Convention: no normalising factor. The source's hypotheses, a fusion category with a ribbon structure `θ`, are dropped. An entry is the default `0` when the trace is not a unique scalar multiple of the identity of the unit object, which does not happen when `End 𝟙 = k`.

See more: egno-tensor-categories p.241 -/
noncomputable def sMatrix (θ : 𝟭 C ≅ 𝟭 C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun a b => endScalar k (sPairing θ a.rep b.rep)

/-- A pre-modular category is modular when its S-matrix is non-degenerate: there are
finitely many isomorphism classes of simple objects and the S-matrix, as a bilinear form,
has trivial left and right kernels.

See more: egno-tensor-categories p.241 -/
def IsModular (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsPremodular k θ ∧ ∃ _ : Finite (SimpleClass C), (sMatrix k θ).Nondegenerate

/-- For an enumerated set of labels, nondegeneracy of the Hopf link
pairing is equivalent to invertibility of its matrix. -/
theorem isModular_iff_isUnit_sMatrix [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) :
    IsModular k θ ↔ IsPremodular k θ ∧ IsUnit (sMatrix k θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero]
  exact ⟨fun ⟨p, _, h⟩ => ⟨p, h⟩, fun ⟨p, h⟩ => ⟨p, inferInstance, h⟩⟩

end CatLib.TensorCategory
