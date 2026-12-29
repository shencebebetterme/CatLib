/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:58:43 +08:00
-/
module

import CatLib.Models.SlTwo.ExtensionRealization

/-! # Regression tests for the full connected étale ADE classification -/

open CatLib SlTwo CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

example : IsConnectedEtaleAlgebraObject ℂ SU2.E8.algebra.X := SU2.E8.etale

example (i : Weight 28) :
    Module.finrank ℂ (SU2.line 28 i ⟶ SU2.E8.algebra.X) =
      if i.val ∈ ({0, 10, 18, 28} : Finset ℕ) then 1 else 0 :=
  SU2.E8.mult i

example : Nat.card (SimpleClass (RightModules SU2.E8.algebra.X)) = 8 := SU2.E8.rank

example (A : Mon (SU2 28)) (h : IsConnectedEtaleAlgebraObject ℂ A.X)
    (r : Nat.card (SimpleClass (RightModules A.X)) = 8) : Nonempty (A ≅ SU2.E8.algebra) :=
  SU2.E8.unique A h r

example (r : ℕ) :
    (∃ A : Mon (SU2 28), IsConnectedEtaleAlgebraObject ℂ A.X ∧
      Nat.card (SimpleClass (RightModules A.X)) = r ∧
      ∀ B : Mon (SU2 28), IsConnectedEtaleAlgebraObject ℂ B.X →
        Nat.card (SimpleClass (RightModules B.X)) = r → Nonempty (B ≅ A)) ↔
    r = 29 ∨ r = 16 ∨ r = 8 := by
  rw [SU2.extension_classification]
  omega

example {k : ℕ} (hk : 1 ≤ k) (G : RootedGraph) (h : G.IsExtensionDiagram (k+2)) :
    ∃ A : Mon (SU2 k), IsCommMonObj A.X ∧
      Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1 ∧
      (RibbonCategory.ribbon (C:=SU2 k)).θ.hom.app A.X = 𝟙 A.X ∧
      (∃ (t : A.X ⟶ 𝟙_ (SU2 k)) (p : ExactPairing A.X A.X),
        η[A.X] ≫ t = 𝟙 _ ∧ p.evaluation' = μ[A.X] ≫ t) ∧
      (∀ M : RightModules A.X, IsFiniteSemisimple M) ∧
      ∃ e : SimpleClass (RightModules A.X) ≃ G.V, ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ SU2.line k ⟨1, by omega⟩ ⊙ₗ i.rep) := by
  obtain ⟨A,et,adj,_⟩ := SU2.extension_realization hk h
  have twist := (SU2.standard_positive k).twist_eq_id et
  obtain ⟨comm,conn,pair,_⟩ :=
    ((SU2.standard_positive k).connectedEtale_iff_normalized A.X twist).mp et
  exact ⟨A,comm,conn,twist,pair,RightModules.semisimple_of_fusion ℂ et.1.2,adj⟩

#print axioms CatLib.SlTwo.SU2.E8.associative
#print axioms CatLib.SlTwo.SU2.E8.exists_etale
#print axioms CatLib.SlTwo.SU2.E8.graph
#print axioms CatLib.SlTwo.SU2.E8.unique
#print axioms CatLib.SlTwo.SU2.extension_classification
#print axioms CatLib.SlTwo.SU2.extension_realization
#print axioms CatLib.SlTwo.SU2.extension_realization_iff
#print axioms CatLib.SlTwo.SU2.extension_graph_small
