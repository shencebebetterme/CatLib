/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:14:45 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Coregular
public import CatLib.HopfAlgebra.QuasiRep.Regular
public import CatLib.TensorCategory.IntegralFiber.SelfDual

/-! # Finite-dimensional quasi-Hopf algebras are Frobenius (EGNO 6.4.5)

Choose a free cyclic vector of the regular projective and transport its
self-duality across evaluation. The coordinate formula exhibits exactly
the transpose of right multiplication on the dual of the algebra.
-/

@[expose] public section
namespace CatLib.QuasiBialgebra.IsQuasiHopf
open CategoryTheory FiniteModuleRep
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {H : Type v} [Field k] [IsAlgClosed k] [Ring H] [Algebra k H]
    [FiniteDimensional k H] {Q : QuasiBialgebra k H} (h : Q.IsQuasiHopf)

include h

/-- The Frobenius isomorphism in coordinates, with the action convention
made explicit for later calculations with integrals. -/
theorem exists_frobeniusEquiv :
    ∃ e : H ≃ₗ[k] Module.Dual k H, ∀ a b c : H, e (a * b) c = e b (c * a) := by
  obtain ⟨s, hs⟩ := h
  let := s.finiteTensorCategory hs
  let := FiniteAbelianCategory.finite_simples (k := k) (C := FiniteModuleRep k H)
  let P := SimpleProjectiveCovers.choose k (FiniteModuleRep k H)
  have J : QuasiFiberStructure k (forget k H) := Q.quasiFiberStructure
  have hP : P.IsIntegral k := (P.isIntegral_iff_exists_quasiFiber k).mpr ⟨_, ⟨J⟩⟩
  let R := P.integralRegularObject k hP
  obtain ⟨x, hx⟩ := J.exists_regular_vector P hP
  have reg : Function.Bijective (R.eval x) := by
    rw [← endEvaluation_comp_endAlgEquivOfLarge]
    exact hx.comp (endAlgEquivOfLarge k H).bijective
  obtain ⟨i⟩ := P.integralRegularObject_selfDual k hP
  exact s.exists_frobeniusEquiv_of_selfDual hs reg i

/-- EGNO 6.4.5. The left regular module is isomorphic to the left
coregular module, over the algebra itself. -/
theorem frobenius :
    letI := coregularModule k H
    Nonempty (H ≃ₗ[H] Module.Dual k H) := by
  let := coregularModule k H
  obtain ⟨e, he⟩ := h.exists_frobeniusEquiv
  exact ⟨{ e.toAddEquiv with map_smul' := fun a b => LinearMap.ext (he a b) }⟩

end CatLib.QuasiBialgebra.IsQuasiHopf
