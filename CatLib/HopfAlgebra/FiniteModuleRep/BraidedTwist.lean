/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:48:14 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TwistCrossing
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # A braided equivalence of module categories recovers a twist

The underlying linear fiber functor need not respect the braiding.
EGNO 5.14.4 supplies the twist from the tensor comparison. The braided
equivalence then identifies the two universal R-matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open CategoryTheory FiniteModuleRep TensorLeg
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A H : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (p : QuasitriangularStructure k A) (q : QuasitriangularStructure k H)

/-- A braided equivalence exhibits `H` as a twisted Hopf algebra of `A`
and takes the universal R-matrix to `(J₂₁)⁻¹ R J`. -/
theorem exists_twist_of_braided
    (E : letI := braidedCategory p
         letI := braidedCategory q
         LinearBraidedEquivalence k (FiniteModuleRep k A) (FiniteModuleRep k H)) :
    ∃ J : BialgebraTwist k A, letI := TwistedBy.hopfAlgebra J.property
      ∃ e : H ≃ₐc[k] TwistedBy J.val,
        TensorProduct.map e.toAlgEquiv.toLinearMap e.toAlgEquiv.toLinearMap q.R.val =
          (p.twist J.property).R.val := by
  let := braidedCategory p
  let := braidedCategory q
  let L := E.equiv.functor
  let P : FiberFunctor k (FiniteModuleRep k A) := {
    F := L ⋙ forget k H
    fiber := ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun X =>
      (isFiberFunctor k H).finite (L.obj X)⟩ }
  obtain ⟨J, i, hi⟩ := BialgebraTwist.exists_fiber P
  let := TwistedBy.hopfAlgebra J.property
  let j : J.fiber.F ≅ L ⋙ forget k H := i.symm
  let : j.hom.IsMonoidal := inferInstanceAs i.inv.IsMonoidal
  refine ⟨J, J.pullback E.equiv j, ?_⟩
  exact J.pullback_R p q E.equiv j (fun X Y =>
    Functor.LaxBraided.braided (F := E.equiv.functor) X Y)

end CatLib.QuasitriangularStructure
