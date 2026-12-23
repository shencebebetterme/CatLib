/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:43:50 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.SemisimpleTower
public import CatLib.OperatorAlgebra.Subfactor.Stabilization
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence

/-! # Fullness alone detects finite depth at finite index -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor.Embedding.Amplification
open CategoryTheory MonoidalCategory FiniteDepth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
    {F : Standard N} {G : Standard M} {S : Embedding F G} (A : Amplification S)

def towerEquiv (n : ℕ) : S.tower n ≃ₐ[ℂ] End (tensorPowerObject A.finite.basis.canonical n) :=
  endAlgEquivOfIso ℂ (tensorPowerCongr A.finite.bimoduleIso n)

include A in
/-- All tensor-power endomorphism algebras are finite semisimple, even
when infinitely many simple summands occur over the whole tower. -/
theorem level (n : ℕ) :
    FiniteDimensional ℂ (S.tower n) ∧ IsSemisimpleRing (S.tower n) := by
  obtain ⟨fd,ss⟩ := A.finite.basis.end_power n
  exact ⟨Module.Finite.equiv (A.towerEquiv n).symm.toLinearEquiv,
    (A.towerEquiv n).toRingEquiv.isSemisimpleRing_iff.mpr ss⟩

theorem level_bound (n : ℕ) :
    (Module.finrank ℂ (S.tower n) : ℝ) ≤ A.jonesIndex ^ (2*n) := by
  rw [(A.towerEquiv n).toLinearEquiv.finrank_eq,
    (End.linearEquiv (R:=ℂ) (X:=tensorPowerObject A.finite.basis.canonical n)).finrank_eq,
    A.index_eq,← A.finite.basis_index,two_mul]
  exact A.finite.basis.hom_bound n n

include A in
theorem finite_depth_iff :
    (∃ (I : Type) (_ : Finite I), Nonempty (System ℂ I S.bimodule)) ↔
      ∃ n, Full (stepProjection S.unitRetract n) := by
  rw [← S.stabilizes_iff]
  exact ⟨fun ⟨n,_,_,h⟩ => ⟨n,h⟩,fun ⟨n,h⟩ => ⟨n,(A.level n).1,(A.level n).2,h⟩⟩

theorem cyclotomic_of_full {n : ℕ} (h : Full (stepProjection S.unitRetract n)) :
    IsCyclotomicInteger (A.jonesIndex : ℂ) := by
  obtain ⟨I,_,⟨D⟩⟩ := A.finite_depth_iff.mpr ⟨n,h⟩
  exact A.cyclotomic D

end CatLib.Subfactor.Embedding.Amplification
