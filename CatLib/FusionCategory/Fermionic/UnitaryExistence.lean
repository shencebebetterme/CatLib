/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:13:59 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Two
public import CatLib.FusionCategory.Unitarity.PseudoUnitary
public import CatLib.QuantumTopology.UnitaryExtension

/-! # The unitary sixteen-fold way over an arbitrary unitary base

The odd component construction gives the first extension. Rotating by Ising
then gives a unitary representative for every marked algebraic class.
-/

public section
namespace CatLib.Fermionic
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

/-- A unitary modular closure, including a unitary marked inclusion. -/
theorem exists_unitary_extension : ∃ X, UnitaryExtends B X := by
  obtain ⟨D,cat,fus,c,u,i,nd,t⟩ := B.base.exists_unitaryMinimalExtension
  let := UnitaryFusionCategory.ofExisting D
  exact ⟨⟨D,nd⟩,unitary_iff.mpr ⟨⟨i,(B.base.minimal_iff i).mpr t⟩,⟨c,u⟩,Unitary.pseudoUnitary D⟩⟩

/-- The sixteen unitary modular closures exhaust *all* algebraic minimal
extensions up to braided equivalence preserving the positive twists. -/
theorem unitary_sixteen :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i) := by
  obtain ⟨_,h⟩ := exists_unitary_extension B
  exact h.exhausts

/-- Every lift to the Witt group has a unitary representative over this base. -/
theorem unitary_iff_baseChange (x : WittGroup ℂ) :
    (∃ X, UnitaryExtends B X ∧ Witt.classOf X = x) ↔
      SuperWitt.baseChange ℂ x = SuperWitt.classOf B := by
  obtain ⟨X,h⟩ := exists_unitary_extension B
  rw [h.spectrum, ← (unitary_iff.mp h).1.baseChange, SuperWitt.baseChange_eq_iff]

theorem card_unitary :
    Nat.card {c : WittGroup ℂ // ∃ Y, UnitaryExtends B Y ∧ Witt.classOf Y = c} = 16 := by
  obtain ⟨_,h⟩ := exists_unitary_extension B
  exact h.card

variable {B} {X : Witt.Model ℂ}

/-- The equivalence to a unitary representative respects the specified
embedding, even if the original target has no chosen dagger. -/
theorem unitary_representative {i : LinearBraidedEmbedding ℂ B.C X.C}
    (hi : SuperWitt.IsMinimalExtension B X i) :
    ∃ (Y : Witt.Model ℂ) (j : LinearBraidedEmbedding ℂ B.C Y.C),
      UnitaryExtends B Y ∧ SuperWitt.IsMinimalExtension B Y j ∧ i.Over j := by
  obtain ⟨Y,y,e⟩ := (unitary_iff_baseChange B (Witt.classOf X)).mpr
    (show Extends B X from ⟨i,hi⟩).baseChange
  obtain ⟨j,hj⟩ := (unitary_iff.mp y).1
  exact ⟨Y,j,y,hj,(Extension.over_iff hi hj).mpr e.symm⟩

/-- Positivity holds even for the original algebraic realization. -/
theorem Extends.pseudoUnitary (x : Extends B X) : IsPseudoUnitary X.C := by
  obtain ⟨i,hi⟩ := x
  obtain ⟨Y,_,y,_,e,_⟩ := unitary_representative hi
  exact positive_equivalence (X := Y) (Y := X) e.symm (unitary_iff.mp y).2.2

/-- Specialize the general existence theorem to a base of dimension two. -/
theorem unitary_two (d : fusionGlobalFPDim (C := B.C) ℂ = 2) :
    ∃ U, Sixteen (B := B) U := by
  obtain ⟨_,h⟩ := exists_unitary_extension B
  exact h.two d

end CatLib.Fermionic
