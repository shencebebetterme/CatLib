/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:26:11 +08:00
-/
module

public import CatLib.TemperleyLieb.FusionStep
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # The self-duality of a Temperley–Lieb strand

The two snake composites are straight strands with no closed components.
Closing the cup by the cap gives one loop, including over rings where
the loop value is zero or a zero divisor.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [CommRing k] (δ : k)
local notation "X" => TLCat.obj k δ 1
local notation "strand" => Finsupp.single (Diagram.id 1) (1 : k)
local notation "cup" => Finsupp.single Diagram.cup (1 : k)
local notation "cap" => Finsupp.single Diagram.cap (1 : k)

/-- Any stack between single strands with no closed component straightens. -/
theorem compose_single_strand {n : ℕ} (a : Diagram 1 n) (b : Diagram n 1)
    (no : a.loops b = 0) :
    compose δ (Finsupp.single a 1) (Finsupp.single b 1) = strand := by
  rw [compose_single_single,no,pow_zero,one_mul,one_mul,Diagram.eq_id_one (a.comp b)]

/-- The elementary cup and cap exhibit the generating strand as its own dual. -/
@[instance_reducible] def strandPairing : ExactPairing X X where
  coevaluation' := cup
  evaluation' := cap
  coevaluation_evaluation' := by
    change compose δ (tensorLin strand cup)
      (compose δ (Finsupp.single (Diagram.id 3) 1) (tensorLin cap strand)) =
      compose δ strand strand
    rw [compose_id_left,compose_id_left,tensorLin_single_single,tensorLin_single_single,one_mul]
    exact compose_single_strand k δ _ _ (by decide +kernel)
  evaluation_coevaluation' := by
    change compose δ (tensorLin cup strand)
      (compose δ (Finsupp.single (Diagram.id 3) 1) (tensorLin strand cap)) =
      compose δ strand strand
    rw [compose_id_left,compose_id_left,tensorLin_single_single,tensorLin_single_single,one_mul]
    exact compose_single_strand k δ _ _ (by decide +kernel)

theorem strandPairing_loop :
    (strandPairing k δ).coevaluation' ≫ (strandPairing k δ).evaluation' =
      δ • 𝟙 (𝟙_ (TLCat k δ)) := by
  change compose δ cup cap = δ • Finsupp.single (Diagram.id 0) (1 : k)
  have h := Diagram.bend_id_loops_flip 0
  rw [Diagram.bend_id,eq_of_heq (Diagram.id_zero_tensor_heq Diagram.cup)] at h
  rw [compose_single_single,Diagram.eq_id_zero (Diagram.cup.comp Diagram.cap),
    Diagram.cap,h,pow_one,
    one_mul,one_mul,Finsupp.smul_single,smul_eq_mul,mul_one]

end CatLib.TemperleyLieb
