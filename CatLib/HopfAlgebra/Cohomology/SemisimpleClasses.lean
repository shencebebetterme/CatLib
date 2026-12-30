/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.EvenGenerators
public import CatLib.HopfAlgebra.AntipodeInvolutive
public import CatLib.HopfAlgebra.Cohomology.Semisimple
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section
open CatLib

/-!
# Cocommutative Hopf algebras in characteristic zero

A finite-dimensional cocommutative Hopf algebra over a field of characteristic zero is semisimple
(its antipode is an involution, so its square has trace the dimension), and the cohomology of a
semisimple finite-dimensional Hopf algebra is finite over the empty family of classes.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace CatLib.HopfCohomology

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A finite-dimensional cocommutative Hopf algebra in characteristic zero is semisimple. -/
theorem isSemisimpleRing_of_isCocomm [CharZero k] [Coalgebra.IsCocomm k H] :
    IsSemisimpleRing H := by
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  exact semisimple_of_cocomm k H (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

omit [FiniteDimensional k H] in
/-- Over a semisimple Hopf algebra `Ext^•(k, V)` is finite over any classes. -/
theorem isFiniteOver_of_isSemisimpleRing [IsSemisimpleRing H] {ι : Type*}
    (χ : ι → EvenClass k H) (V : ModuleCat.{u} H) [FiniteDimensional k V] : IsFiniteOver χ V := by
  refine IsFiniteOver.of_finite 1 (fun n => ?_) (fun n hn => ?_)
  · rcases n with _ | n
    · have : FiniteDimensional k (HopfCohomology.trivial k H) :=
        (trivialModuleEquiv k H).symm.finiteDimensional
      have := finite_hom k H (HopfCohomology.trivial k H) V
      exact Module.Finite.equiv (Ext.linearEquiv₀ (R := k)).symm
    · have := Module.projective_of_isSemisimpleRing H (HopfCohomology.trivial k H)
      have : Subsingleton (Ext.{u} (HopfCohomology.trivial k H) V (n + 1)) :=
        ⟨fun a b => (a.eq_zero_of_projective).trans (b.eq_zero_of_projective).symm⟩
      infer_instance
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    have := Module.projective_of_isSemisimpleRing H (HopfCohomology.trivial k H)
    exact ⟨fun a b => (a.eq_zero_of_projective).trans (b.eq_zero_of_projective).symm⟩

omit [FiniteDimensional k H] in
/-- The cohomology of a semisimple Hopf algebra is finite over no classes. -/
theorem hasFiniteCohomology_of_isSemisimpleRing [IsSemisimpleRing H] :
    HasFiniteCohomology k H :=
  ⟨0, Fin.elim0, fun V _ => isFiniteOver_of_isSemisimpleRing _ V⟩

end CatLib.HopfCohomology

end
