/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:43:48 +08:00
-/
module

public import CatLib.Models.WZW.Quantum
public import CatLib.Modular.WZW.TripleEdgeAction

/-! # The singleton alcoves from quantum-group modules

The highest module of the vacuum is the unit. In a singleton alcove this
proves tensor closure using the unitor alone, and the vacuum character
holds by the minuscule calculation. This gives the quantum-group construction
at level zero for every Dynkin type and also at level one for E₈.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace Weight

theorem vacuum_isMinuscule (t : DynkinType) (k : ℕ) : (vacuum t k).IsMinuscule := by
  intro i
  simp [vector_vacuum]

theorem vacuum_hasAlcoveCharacter (t : DynkinType) (k : ℕ) : (vacuum t k).HasAlcoveCharacter :=
  (vacuum t k).hasAlcoveCharacter_of_minuscule (vacuum_isMinuscule t k)

end Weight

namespace DynkinType
variable (t : DynkinType) (k : ℕ) [Subsingleton (Weight t k)]

theorem singletonCharacters (a : Weight t k) : a.HasAlcoveCharacter := by
  rw [Subsingleton.elim a (Weight.vacuum t k)]
  exact Weight.vacuum_hasAlcoveCharacter t k

/-- The only product that needs checking is the square of the vacuum. -/
theorem singletonTensorClosed : (t.longestAction k).TensorClosed (t.singletonCharacters k) := by
  let h := t.longestAction k
  let hw := t.singletonCharacters k
  let := h.projectedTensorCategory
  intro a b
  rw [Subsingleton.elim a (Weight.vacuum t k)]
  let Y := h.projectedAlcove hw b
  let e := ((h.projectedVacuumIso hw) ⊗ᵢ Iso.refl Y) ≪≫ λ_ Y
  exact (simpleSupport (h.support hw)).prop_of_mono e.hom (h.projected_mem hw b)

end DynkinType

namespace Model

/-- With the longest action established for every type, the remaining
inputs are the character formula and tensor closure. -/
abbrev ofAlcove (t : DynkinType) (k : ℕ) (hw : ∀ a : Weight t k, a.HasAlcoveCharacter)
    (hc : (t.longestAction k).TensorClosed hw) : Model t k :=
  quantum (t.longestAction k) hw hc

/-- The full quantum-group construction for any singleton alcove. -/
abbrev quantumSingleton (t : DynkinType) (k : ℕ) [Subsingleton (Weight t k)] : Model t k :=
  ofAlcove t k (t.singletonCharacters k) (t.singletonTensorClosed k)

theorem quantumSingleton_normalizedS (t : DynkinType) (k : ℕ) [Subsingleton (Weight t k)]
    (a b : Weight t k) :
    let m := quantumSingleton t k
    (RibbonCategory.ribbon (C := m.C)).sMatrix ℂ (m.labels a) (m.labels b) = 1 := by
  let m := quantumSingleton t k
  have e : t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) *
      (RibbonCategory.ribbon (C := m.C)).sMatrix ℂ (m.labels a) (m.labels b) = t.normalizedS k a b :=
    congrFun (congrFun (t.singletonTensorClosed k).normalizedS a) b
  rw [t.normalizedS_singleton, t.normalizedS_singleton, one_mul] at e
  exact e

/-- Every type at level zero, with the actual quotient of type-one modules. -/
abbrev quantumLevelZero (t : DynkinType) : Model t 0 := quantumSingleton t 0

/-- The level-one E₈ quantum-group category. -/
abbrev quantumE8 : Model .E₈ 1 :=
  letI : Subsingleton (Weight .E₈ 1) :=
    ⟨fun a b => (E8LevelOne.eq_vacuum a).trans (E8LevelOne.eq_vacuum b).symm⟩
  quantumSingleton .E₈ 1

end Model
end CatLib.WZW
