/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.VermaModule
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.Coxeter.Length

/-! # Terms and exactness of the BGG resolution (Theorem 8.30) -/

@[expose] public section

namespace CatLib.LieTheory

open scoped DirectSum

variable {K L W ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [Group W] {C : CoxeterMatrix ι} (cs : CoxeterSystem C W)
    (H N : LieSubalgebra K L) [DistribMulAction W (Module.Dual K H)]
    (ρ μ : Module.Dual K H)

/-- For the Cartan and positive subalgebras `H` and `N`, degree `k` contains one Verma
module for each Weyl element of Coxeter length `k` in `cs`. Its highest weight is obtained
by translating `μ` by the Weyl vector `ρ`, acting by that element, and translating back. -/
abbrev BGGTerm (k : ℕ) :=
  ⨁ w : {w : W // cs.length w = k}, VermaModule H N (shiftedWeight ρ w.val μ)

/-- The conclusion of Theorem 8.30 for a dominant integral weight `μ` and its simple
highest weight quotient `V = L(μ)`. The maps lower the degree of the Verma sums by one.
At degree zero the incoming image is the kernel of the surjection onto `V`. At every
higher degree the incoming image equals the outgoing kernel. For a finite Weyl group the
sum above the longest length is empty, so exactness includes injectivity at the top. -/
def HasBGGResolution (V : Type*) [AddCommGroup V] [Module (UniversalEnvelopingAlgebra K L) V] :
    Prop :=
  let U := UniversalEnvelopingAlgebra K L
  let T := BGGTerm cs H N ρ μ
  ∃ (d : (k : ℕ) → T (k + 1) →ₗ[U] T k) (augmentation : T 0 →ₗ[U] V),
    Function.Surjective augmentation ∧
    LinearMap.range (d 0) = LinearMap.ker augmentation ∧
    ∀ k, LinearMap.range (d (k + 1)) = LinearMap.ker (d k)

end CatLib.LieTheory
