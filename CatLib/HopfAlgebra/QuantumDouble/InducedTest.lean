/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:19:13 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.QuantumDouble.OrderedPair
public import CatLib.HopfAlgebra.QuantumDouble.Regular

/-! # Testing the double on the induced cofree module

Write B for the dual of the right regular representation. A vector of
the central induction of B is a map from the free generator H to the end.
Its corresponding family is determined by evaluation on 1 ⊗ 1. This
identifies the vector space of the induced module with H ⊗ B.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory MonoidalCategory FiniteModuleRep CentralEnd
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
local notation "B" => cofree k H

attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

variable (P : Presentation (FiniteModuleRep k H))
local notation "Z" => centralInductionObj P B
local notation "p" => endCounit P B

/-- At the central induction of B the testing map is the universal end evaluation. -/
theorem testVector_counit (z : (P.obj B).V) :
    testVector k H Z p z =
      ((P.ev B).app L).hom.hom (z ⊗ₜ[k] (1 : H)) := by
  have h := crossing_endCounit P Z.2 (endCrossing_evaluation P B) L
  exact congrArg (fun f : (P.obj B) ⊗ L ⟶ L ⊗ B => f.hom.hom (z ⊗ₜ[k] (1 : H))) h

/-- The regular module represents evaluation, and the end represents natural families. -/
theorem testVector_bijective : Function.Bijective (testVector k H Z p) := by
  let e := ((regularHomEquiv k H (P.obj B)).symm.toEquiv.trans (P.homEquiv L B)).trans
    (regularNatEquiv k H B).toEquiv
  have he : ∀ z : (P.obj B).V, testVector k H Z p z = e z := by
    intro z
    rw [testVector_counit]
    let f := (regularHomEquiv k H (P.obj B)).symm z
    change _ = ((P.homEquiv L B f).app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H))
    rw [P.homEquiv_app]
    change _ = ((P.ev B).app L).hom.hom (f.hom.hom (1 : H) ⊗ₜ[k] (1 : H))
    rw [show f.hom.hom (1 : H) = z from (regularHomEquiv k H _).apply_symm_apply z]
  exact (funext he).symm ▸ e.bijective

/-- All functionals on central representations lift to the induced B. -/
theorem exists_central_functional (W : Center C) (q : Module.Dual k W.1.V) :
    ∃ f : W ⟶ Z, ∀ w : W.1.V, cofreeCounit k H ((p).hom.hom (f.f.hom.hom w)) = q w := by
  let g := toCofree k H W.1 q
  let f := centralEndLift P Z.2 (endEvaluation_detects P B) (endCrossing_evaluation P B) W g
  refine ⟨f, fun w => ?_⟩
  have h : f.f ≫ p = g := endLift_counit P W g
  exact (congrArg (fun m : W.1 ⟶ B => cofreeCounit k H (m.hom.hom w)) h).trans
    (cofreeCounit_toCofree k H W.1 q w)

/-- One matrix coefficient at the induced cofree object separates natural endomorphisms. -/
theorem induced_ext {a b : reconstructed k H}
    (h : ∀ z : Z.1.V, cofreeCounit k H ((p).hom.hom ((a.asHom.app Z).hom z)) =
      cofreeCounit k H ((p).hom.hom ((b.asHom.app Z).hom z))) : a = b := by
  apply action_ext
  intro W w
  apply (Module.evalEquiv k W.1.V).injective
  apply LinearMap.ext
  intro q
  obtain ⟨f, hf⟩ := exists_central_functional k H P W q
  have nat (c : reconstructed k H) :
      (c.asHom.app Z).hom (f.f.hom.hom w) = f.f.hom.hom ((c.asHom.app W).hom w) :=
    congrArg (fun t : W.1.V ⟶ Z.1.V => t.hom w) (c.asHom.naturality f)
  change q ((a.asHom.app W).hom w) = q ((b.asHom.app W).hom w)
  rw [← hf, ← hf, ← nat a, ← nat b]
  exact h _

end CatLib.QuantumDouble
