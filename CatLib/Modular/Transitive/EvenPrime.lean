/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:11:29 +08:00
-/
module

public import CatLib.Modular.Transitive.RibbonClassification
public import CatLib.Models.SlTwo.EvenRule

/-! # Primeness and twist order from the odd-level even fusion table -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo SlTwo.SU2
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
open Tadpole ClosedSimpleClasses
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    {r : RibbonStructure C}
local notation "Sub" => ClosedSimpleClasses ℂ C

variable {k : ℕ}
set_option backward.isDefEq.respectTransparency false

omit [Fintype (SimpleClass C)] in
theorem even_prime (hk : 3 ≤ k) (odd : k % 2 = 1)
    (e : Fin (k/2+1) ≃ SimpleClass C) (u : e 0 = fusionUnitClass ℂ)
    (tab : categoryTable ℂ e = evenTable k) : Prime (⊤ : Sub) := by
  let g : Fin (k/2+1) := ⟨1,by omega⟩
  have n : e g ≠ fusionUnitClass ℂ := by
    rw [← u]
    exact fun p => absurd (congrArg Fin.val (e.injective p)) (by simp [g])
  constructor
  · intro h
    have m : e g ∈ (⊤ : Sub) := trivial
    rw [h] at m
    exact n m
  exact fun A _ => even_closed odd e tab A

theorem even_prime_action (r : RibbonStructure C) (hk : 3 ≤ k) (pr : (k+2).Prime)
    (e : Fin (k/2+1) ≃ SimpleClass C) (u : e 0 = fusionUnitClass ℂ)
    (tab : categoryTable ℂ e = evenTable k) :
    Action r ∧ Prime (⊤ : Sub) ∧ ribbonTwistLevel r = k+2 := by
  have ind := even_independent hk pr e tab
  have h := ind.action (r.isModular_iff_isMugerNondegenerate.mpr ind.ambient)
  have o := pr.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at o
  have p := even_prime hk (by omega) e u tab
  refine ⟨h,p,?_⟩
  obtain ⟨M⟩ := h.even_data p
  have q := Fintype.card_congr (M.label.trans e.symm)
  rw [Fintype.card_fin,Fintype.card_fin] at q
  have := M.large
  have := M.odd
  omega

end CatLib.Transitive
