/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:05:29 +08:00
-/
module

public import CatLib.Classification.RankFive.AdjointEight.Gauge
public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.FusionCategory.FSymbol.Five.Vertices
public import CatLib.FusionCategory.FSymbol.Vacuum
public import CatLib.Models.Fibonacci.Parameters
import Mathlib.Tactic.LinearCombination

/-!
# Tensor forms of the level-eight adjoint category

Rigidity of the three noninvertible labels makes the three required
vacuum coefficients nonzero. Given any two categories with the rule,
their vacuum coefficients on the generating label agree either directly
or after an automorphism reversing the sign of the square root of five.
Comparison of the trivalent bases therefore gives a tensor equivalence
preserving the prescribed labels. No braiding or pivot is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.AdjointEight
open CategoryTheory MonoidalCategory FSymbol Five
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "R" => table Model.adjointSU2Level8
local notation "s₅" => (Real.sqrt 5 : ℂ)

theorem free : ∀ a b c, R a b c ≤ 1 := by decide +kernel

private theorem vacuum_root {a : ℂ} (h : a ^ 2 - 3 * a + 1 = 0) :
    a = (3 + s₅) / 2 ∨ a = (3 - s₅) / 2 := by
  have sq : s₅ ^ 2 = 5 := by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5))
  have e : (a - (3 + s₅)/2) * (a - (3 - s₅)/2) = 0 := by linear_combination h - sq/4
  simpa only [mul_eq_zero,sub_eq_zero] using e

private theorem related {a b : ℂ} (ha : a ^ 2 - 3 * a + 1 = 0)
    (hb : b ^ 2 - 3 * b + 1 = 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, a = σ b := by
  obtain ⟨σ,m,_⟩ := Fibonacci.exists_oriented_yangLee
  rcases vacuum_root ha with u | u <;> rcases vacuum_root hb with v | v
  · exact ⟨AlgEquiv.refl,u.trans v.symm⟩
  · exact ⟨σ,by rw [u,v,map_div₀,map_sub,map_ofNat,map_ofNat,m,sub_neg_eq_add]⟩
  · exact ⟨σ,by rw [u,v,map_div₀,map_add,map_ofNat,map_ofNat,m,sub_eq_add_neg]⟩
  · exact ⟨AlgEquiv.refl,u.trans v.symm⟩

variable {X Y : Type*} [Category* X] [FusionCategory ℂ X] [Category* Y] [FusionCategory ℂ Y]
    {e : Label ≃ SimpleClass X} {f : Label ≃ SimpleClass Y}
    (h : categoryTable ℂ e = R) (k : categoryTable ℂ f = R)

include h

/-- The table makes every simple self-dual. -/
theorem rigid_vertices (P : Vertices R e) : Rigid P.solution := by
  have vac (i : Label) : P.model.fSymbol i i i i 0 0 ≠ 0 := by
    have a : e i = fusionDualClass ℂ (e i) :=
      by simpa only [show dual Model.adjointSU2Level8 i = i by fin_cases i <;> rfl] using
        ((table_laws .adjointSU2Level8).simple_labels ℂ e h).2 i
    let pairing : ExactPairing (e i).rep (e i).rep :=
      exactPairingCongrRight (X := (e i).rep)
        (eqToIso (congrArg SimpleClass.rep a) ≪≫ fusionDualClassRepIso ℂ (e i))
    let : ExactPairing (P.model.X i) (P.model.X i) := by
      rw [P.objects]
      exact pairing
    exact P.model.vacuum_ne_zero P.unital i i
  exact ⟨vac 1,vac 2,vac 3⟩

include k

/-- A linear monoidal equivalence over a field automorphism matching all simple labels. -/
theorem tensor_form :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := Y) σ.toRingEquiv
      ∃ E : X ≌ Y, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (f i).rep) := by
  obtain ⟨P⟩ := Vertices.exists_of_table (table_laws .adjointSU2Level8) free h
  obtain ⟨Q⟩ := Vertices.exists_of_table (table_laws .adjointSU2Level8) free k
  have a := rigid_vertices h P
  obtain ⟨σ,m⟩ := related a.quadratic (rigid_vertices k Q).quadratic
  let T := Q.conjugate σ.toRingEquiv
  have u := (conjugate_categoryTable σ.toRingEquiv f).trans k
  let := FusionCategory.conjugate (C := Y) σ.toRingEquiv
  exact ⟨σ,P.marked_equivalence T (a.matching (rigid_vertices u T) m)⟩

end CatLib.RankFive.AdjointEight
