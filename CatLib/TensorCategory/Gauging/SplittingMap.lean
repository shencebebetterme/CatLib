/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The image of a Galois splitting under a braided functor.
-/
public import CatLib.TensorCategory.Pivotal.BraidedMate
public import CatLib.TensorCategory.Pivotal.LeftLoop
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section
/-! # Galois splittings under braided functors -/

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Obj

universe w v v' u u'

namespace CatLib.TensorCategory.Gauging

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] {A : C}

variable [MonObj A]

/-- The image of a commutative algebra is commutative. -/
theorem isCommMonObj_map [IsCommMonObj A] : IsCommMonObj (F.obj A) where
  mul_comm := by
    rw [Functor.obj.μ_def, ← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
      IsCommMonObj.mul_comm]

variable [Preadditive C] [Preadditive D] [F.Additive] {ι : Type w} [Fintype ι] [DecidableEq ι]
  {σ : ι → (A ⟶ A)}

end CatLib.TensorCategory.Gauging
