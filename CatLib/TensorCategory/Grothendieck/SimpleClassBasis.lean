/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.TensorCategory.Grothendieck.Fusion
public import CatLib.TensorCategory.FusionSubcategory

@[expose] public section
open CatLib
/-! # The Grothendieck ring of a fusion category in the basis of the simple objects -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C] [Fintype (SimpleClass C)]

/-- In a fusion category over an algebraically closed field, the class of an object `X` in the
Grothendieck ring is the sum of the classes of the simple objects `a` with the multiplicities
`dim Hom(a, X)`. -/
theorem mk_eq_sum_finrank_smul (X : C) :
    (of X : GrothendieckRing C) =
      ∑ a : SimpleClass C, (Module.finrank k (a.rep ⟶ X) : ℤ) • of a.rep := by
  let := AdmitsMultitensor.rigidCategory k C
  let := AdmitsLocallyFinite.toAbelian k C
  have := AdmitsMultitensor.monoidalPreadditive k (C := C)
  let := AdmitsMultifusion.withDuals k C
  conv_lhs => rw [← (compositionBasis k).sum_repr (of X)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [compositionBasis_apply]
  exact congrArg (· • of i.rep)
    (coordinates_hom k (IsMultifusionCategory.semisimple (k := k)) X i)

end CatLib.GrothendieckRing
