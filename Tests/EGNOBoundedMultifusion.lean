/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:11:11 +08:00
-/
import CatLib.FusionCategory.Finiteness.BoundedIndecomposable

noncomputable section
open CategoryTheory CatLib MonoidalCategory
universe u w
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {J : Type w}
    (C : J → Type u) [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)]

example (hc : ∀ j, IsIndecomposableMultitensorCategory (C j)) {r b : ℕ}
    (hr : ∀ j, Nat.card (SimpleClass (C j)) ≤ r)
    (hb : ∀ j, ∀ x y z : SimpleClass (C j), fusionMultiplicity k x.rep y.rep z.rep ≤ b) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  BlockMorita.finite_indecomposable_of_bounds k C hc hr hb

example (j : J) (U : C j) (s : Retract U (𝟙_ (C j))) : MultifusionCategory k (BlockMorita.Block s s) :=
  BlockMorita.blockMultifusion k s

#print axioms BlockMorita.blockMultifusion
#print axioms BlockMorita.diagonalMultiplicity_multifusion
#print axioms BlockMorita.finite_indecomposable_of_bounds
