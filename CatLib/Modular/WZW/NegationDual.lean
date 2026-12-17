/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:55:05 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeDual
public import CatLib.Modular.WZW.MaximalHeight
public import CatLib.Modular.WZW.HighestProjection

/-! # Self-duality from invariance of the weight support under negation

If every negative of an occurring degree occurs, the contragredient
contains the original highest degree and has no higher weight. This
is enough to identify the simple module, without a character formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open DynkinType CategoryTheory MonoidalCategory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

theorem selfDual_of_negation
    (h : ∀ i, ∃ j, a.alcoveModule.p.degree j = -a.alcoveModule.p.degree i) :
    Nonempty (a.integrableModuleᘁ ≅ a.integrableModule) := by
  let X := a.integrableModuleᘁ
  let : Simple X.obj := simple_rightDual_of_simple ℂ a.alcoveModule
  obtain ⟨i,hi⟩ := degree_of_proj a.integrableModule a.alcoveVector_highest.proj
    a.alcoveVector_highest.ne_zero
  obtain ⟨j,hj⟩ := h i
  have he : X.obj.p.degree j = a.degree := by
    change -a.alcoveModule.p.degree j = _
    rw [hj,neg_neg]
    exact hi
  have hm (l : X.obj.Index) : t.height (X.obj.p.degree l) ≤ t.height a.degree := by
    obtain ⟨r,hr⟩ := h l
    change t.height (-a.alcoveModule.p.degree l) ≤ _
    rw [← hr]
    exact a.basis_height_le a.coord_factorial_ne_zero a.alcoveVector_highest r
  have hx := highest_of_degree X a ((X.obj.p.proj_basis _ j).trans (ite_eq_left he))
    (X.obj.p.basis.ne_zero j) hm
  exact ⟨(typeOne (t.quantumDatum k)).isoMk (a.simpleIso a.realizable hx).symm⟩

end CatLib.WZW.Weight
