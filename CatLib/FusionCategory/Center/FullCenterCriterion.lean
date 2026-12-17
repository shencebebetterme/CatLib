/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:50:28 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterReconstruction
public import CatLib.TensorCategory.Module.SimpleAlgebraDual
public import CatLib.FusionCategory.MoritaWitness

/-! # Full centers distinguish Morita classes of simple algebras

Kong and Runkel, *Morita classes of algebras in modular tensor categories*,
Theorem 1.1. In the Drinfeld-center formulation it is enough to work in
a complex fusion category. Simplicity as a bimodule implies exactness,
so we do not need an additional nondegeneracy condition on the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (A B : Mon C)
  [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]
  [Simple ((Bimodule.toActionModules B B).obj (Bimod.regular B))]

/-- The right modules of a simple algebra form a nonzero indecomposable
semisimple module category. -/
theorem Bimodule.simple_modules :
    Nonempty (SimpleClass (RightModules A.X)) ∧
    (∀ m : RightModules A.X, IsFiniteSemisimple m) ∧
    IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X) := by
  let := RightModules.finiteAbelian ℂ A
  let := RightModules.linearModuleCategory ℂ A.X
  let := FusionCategory.projective ℂ (𝟙_ C)
  have ss := (exact_of_simple ℂ A).semisimple ℂ
  let := finiteTensorOfSimple ℂ A
  let := simple_dual_unit ℂ A
  have sc := split_of_isAlgClosed (DualModuleCategory C (RightModules A.X) ℂ) ℂ (𝟙_ _)
  refine ⟨?_,ss,indecomposable_of_dualUnitScalars ss ℂ sc.surjective⟩
  by_contra empty
  let R := (toActionModules A A).obj (Bimod.regular A)
  apply id_nonzero R
  apply Monad.Algebra.Hom.ext
  exact Semisimple.map_ext_simple (𝟭 (RightModules A.X)) (ss R.A)
    (fun i _ => (empty ⟨i⟩).elim)

namespace FullCenter
variable (P : FullCenter A.X) (Q : FullCenter B.X)

/-- The converse uses only the underlying algebra isomorphism, with
no compatibility condition on half-braidings. -/
theorem morita_of_underlyingIso (a : P.underlyingAlgebra ≅ Q.underlyingAlgebra) :
    AlgebraMoritaEquivalent A B := by
  obtain ⟨na,ss,irr⟩ := Bimodule.simple_modules A
  obtain ⟨nb,tt,jrr⟩ := Bimodule.simple_modules B
  exact (algebraMoritaEquivalent_iff _ _).mpr
    (P.moduleEquivalence_of_underlyingIso ss irr Q tt jrr a)

/-- Theorem 1.1 for any choices of representing full centers. -/
theorem morita_iff :
    AlgebraMoritaEquivalent A B ↔ Nonempty (CommMon.mk P.obj ≅ CommMon.mk Q.obj) := by
  refine ⟨algebraIso_of_morita P Q,fun ⟨e⟩ => ?_⟩
  exact morita_of_underlyingIso A B P Q
    ((Center.forget C).mapMon.mapIso ((CommMon.forget₂Mon _).mapIso e))

theorem morita_iff_underlying :
    AlgebraMoritaEquivalent A B ↔ Nonempty (P.underlyingAlgebra ≅ Q.underlyingAlgebra) := by
  refine ⟨fun h => ?_,fun ⟨a⟩ => morita_of_underlyingIso A B P Q a⟩
  obtain ⟨e⟩ := (morita_iff A B P Q).mp h
  exact ⟨(Center.forget C).mapMon.mapIso ((CommMon.forget₂Mon _).mapIso e)⟩

/-- Canonical version using the equalizer construction, with no choice
of full center supplied by the caller. -/
theorem morita_iff_fullCenter :
    AlgebraMoritaEquivalent A B ↔
      Nonempty (CommMon.mk (ofFusion ℂ A.X).obj ≅ CommMon.mk (ofFusion ℂ B.X).obj) :=
  morita_iff A B _ _

end FullCenter
end CatLib
