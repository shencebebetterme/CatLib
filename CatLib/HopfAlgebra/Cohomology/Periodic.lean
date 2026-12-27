/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:37:58 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Periodic
public import CatLib.HopfAlgebra.Cohomology.Semisimple
public import CatLib.HopfAlgebra.ModuleRep.Projective

/-! # Finite cohomology from a periodic resolution of the trivial module

A degree-two periodicity class on the trivial module acts centrally
on every module. On a finite module multiplication by this class is
surjective from degree zero on, so degrees zero and one suffice.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory CategoryTheory.Abelian MonoidalCategory YonedaAlgebra
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v
variable (k : Type u) (H : Type v) [Field k] [Ring H] [Small.{u} H]

/-- Even classes commute with all self-extensions, also in characteristic two. -/
theorem even_central [Bialgebra k H] (M : ModuleCat.{u} H) {n : ℕ}
    (a : Ext (trivial k H) (trivial k H) (2*n)) (x : YonedaAlgebra M) :
    x * extAction k M (of _ a) = extAction k M (of _ a) * x := by
  induction x using YonedaAlgebra.induction_on with
  | zero => simp
  | of' i f =>
    simpa only [mul_assoc, pow_mul, neg_one_sq, one_pow, one_smul] using
      (extAction_mul_of k M a f).symm
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]

/-- A two-step periodic projective resolution with finite first syzygy
suffices for cohomological finite generation over any Hopf algebra. -/
theorem of_periodic [HopfAlgebra k H] (s : TwoStep (trivial k H))
    [Projective s.P] [Projective s.Q] [FiniteDimensional k s.K] : FiniteGeneration k H := by
  let : FiniteDimensional k (trivial k H) :=
    Module.Finite.equiv (Functor.Monoidal.εIso (ModuleRep.Diagonal.forget k H)).toLinearEquiv
  constructor
  · let := finite_hom k H (trivial k H) (trivial k H)
    let := finite_hom k H s.K (trivial k H)
    exact s.finiteType k
  · intro M m
    let N : ModuleRep.Diagonal k H := M
    let t : TwoStep (𝟙_ (ModuleRep.Diagonal k H)) := s
    let U := ModuleRep.Diagonal.forget k H
    let : FiniteDimensional k (U.obj N) := m
    let : Projective t.P := inferInstanceAs (Projective s.P)
    let : Projective t.Q := inferInstanceAs (Projective s.Q)
    let : FiniteDimensional k (U.obj t.K) := inferInstanceAs (FiniteDimensional k s.K)
    let : Projective ((tensorRight N).obj t.P) := ModuleRep.Diagonal.projective_tensor t.P N
    let : Projective ((tensorRight N).obj t.Q) := ModuleRep.Diagonal.projective_tensor t.Q N
    let X : ModuleCat.{u} H := (tensorRight N).obj t.K
    let : FiniteDimensional k X := ModuleRep.Diagonal.finite_tensor t.K N
    let : FiniteDimensional k (N ⟶ N) := finite_hom k H M M
    let : FiniteDimensional k ((tensorRight N).obj t.K ⟶ N) := finite_hom k H X M
    exact t.exists_generators_of_central (tensorRight N) (λ_ N) k
      (even_central k H M (n := 1) s.period)

end CatLib.HopfCohomology
