/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:33:30 +08:00
-/
import CatLib.TensorCategory.CoendReconstruction.ForgetfulFaces

/-! EGNO 7.22.3 works over every field and does not assume H is finite-dimensional. -/
open CategoryTheory CatLib CatLib.FiniteRightComodule

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]

example (n : ℕ) : Nonempty ((AugmentedHochschild.complex k H (Bialgebra.counitAlgHom k H)).homology n
    ≃ₗ[k] (Hochschild.complex k H).homology n) :=
  ⟨Hochschild.cohomologyEquiv k H n⟩

example (n : ℕ) (t : Hochschild.term k H n) :
    ∃! s : Hochschild.term k H (n+1), ∀ w, Hochschild.matrixValue k H (n+1) s w =
      Hochschild.faces k H n t w :=
  ⟨(Hochschild.d k H n).hom t, Hochschild.d_matrix k H n t,
    fun _ h => (Hochschild.eq_d_iff k H n t _).2 h⟩

#print axioms CatLib.FiniteRightComodule.cochainsEquiv
#print axioms CatLib.FiniteRightComodule.Hochschild.d_matrix
#print axioms CatLib.FiniteRightComodule.Hochschild.eq_d_iff
#print axioms CatLib.FiniteRightComodule.Hochschild.cohomologyEquiv
