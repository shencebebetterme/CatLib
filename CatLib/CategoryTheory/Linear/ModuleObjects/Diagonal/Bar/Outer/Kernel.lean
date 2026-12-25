/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:35:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Defect


/-! # Central ambiguity of a conjugating unit
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "ι" => BialgHom.id k H

theorem conjugation_eq_one (a : Hˣ) :
    conjugation k H a = 1 ↔ ∀ b : H, Commute b a.val := by
  constructor
  · intro h b
    exact ((inner_fixed a b).mp (congrArg (fun f : H ≃ₐ[k] H => f b) h)).symm
  · intro h
    exact AlgEquiv.ext fun b => (inner_fixed a b).mpr (h b).symm

theorem project_eq_one (a : lifts k H) :
    project k H a = 1 ↔ ∃ c : Hˣ, (∀ b, Commute b c.val) ∧ defect k a.val = defect k c := by
  change (QuotientGroup.mk (ad k H a) : BialgebraOuter k H) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨g,hg⟩
    change conjugation k H g.val = conjugation k H a.val at hg
    refine ⟨a.val * g.val⁻¹, (conjugation_eq_one (k := k) _).mp ?_, (defect_eq _ _).mpr ?_⟩
    · rw [map_mul, map_inv, hg, mul_inv_cancel]
    · rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact g.property
  · rintro ⟨c,hc,t⟩
    refine ⟨⟨_,(defect_eq _ _).mp t⟩,?_⟩
    change conjugation k H (c⁻¹ * a.val) = conjugation k H a.val
    rw [map_mul, map_inv, (conjugation_eq_one (k := k) c).mpr hc, inv_one, one_mul]

end CatLib.ModuleObjects.Diagonal.Bar.Outer
