/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:14:32 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TripletHexagon
public import CatLib.Classification.RankFive.RepS4.Classes
public import CatLib.Modular.TrivialTwist
public import CatLib.FusionCategory.Grothendieck.IntegralCharacter
import Mathlib.Tactic.FinCases

/-! # Comparison with the two braided S₄ realizations

Balancing identifies the associator sign with the twist on either
triplet. The sign is positive exactly for the symmetric category.
Consequently forgetting the braiding still separates the two models.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory FusionCenter FSymbol FSymbol.Five
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "T" => RankFive.table RankFive.Model.repS4

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

/-- The sign can be read without choosing a braiding. Every ribbon
structure on any braiding recovers it as the twist of a triplet. -/
theorem parameter_twist (r : RibbonStructure C) :
    binary.parameter e h = twistScalar ℂ r (e 3) := by
  let V := binary.vertices e h
  obtain ⟨g,u,p⟩ := fixed_gauge V.solution
  let Z := V.model.rescale g
  have hex : HexagonForward (V.solution.rescale g u).F Z.rSymbol := by
    have v := Z.rSymbol_hexagon
    rw [show Z = V.model.rescale g from rfl, Realization.rescale_fSymbol] at v
    exact v
  have phase : Z.rSymbol 3 3 3 ^ 2 = binary.parameter e h := by
    rw [p.crossing_square Z.rSymbol hex ((V.unital.rescale _ u).rSymbol_right 3)]
    change 2 * gauge g V.solution.F 3 3 3 3 3 3 = _
    rw [gauge_cube]
    rfl
  let d := fun i => twistScalar ℂ r (e i)
  have app (i) : r.θ.hom.app (Z.X i) = d i • 𝟙 (Z.X i) := by
    change r.θ.hom.app (V.model.X i) = d i • 𝟙 (V.model.X i)
    rw [V.objects]
    exact (twistScalar_smul_id ℂ r _).symm
  have bal := Z.balancing r.tensor d app (s := 3) (t := 3) (u := 3) (by decide +kernel)
  rw [← sq,phase,← mul_assoc] at bal
  have inv : 1 = binary.parameter e h * d 3 :=
    mul_right_cancel₀ (Vafa.twistUnit ℂ r (e 3)).ne_zero ((one_mul _).trans bal)
  calc
    _ = binary.parameter e h * 1 := (mul_one _).symm
    _ = binary.parameter e h * (binary.parameter e h * d 3) :=
      congrArg (binary.parameter e h * ·) inv
    _ = d 3 := by rw [← mul_assoc,← sq,binary.parameter_sq,one_mul]

theorem symmetric_iff_parameter :
    (∀ X Y : C, Centralizes X Y) ↔ binary.parameter e h = 1 := by
  obtain ⟨r,_⟩ := IntegralRule.repS4.exists_positive h
  rw [parameter_twist h r]
  constructor
  · intro s
    obtain ⟨u,n⟩ := FusionTable.entry_hom ℂ h 3 3 3 (by decide)
    exact twist_one_of_fixed_channel ℂ r (s _ _) n
  · intro t
    apply symmetric_of_twist_one ℂ r
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    fin_cases a
    · change twistScalar ℂ r (e 0) = 1
      rw [((table_laws .repS4).simple_labels ℂ e h).1]
      exact twistScalar_vacuum_over ℂ r
    · exact line_twist h r
    · obtain ⟨u,n⟩ := FusionTable.entry_hom ℂ h 2 2 2 (by decide)
      exact twist_one_of_fixed_channel ℂ r (central_doublet h _) n
    · exact t
    · exact (triplet_twists h r).trans t

end

attribute [local instance] BraidedFusionCategory.ofExisting

theorem model_parameter (b : Bool) :
    binary.parameter (model_table b).choose (model_table b).choose_spec =
      (RankFour.RepA4.spin b : ℂ) := by
  have sign := binary.parameter_sq (model_table b).choose (model_table b).choose_spec
  have test := (symmetric_iff_parameter (model_table b).choose_spec).symm.trans
    ((ordinary_iff (model_table b).choose_spec).symm.trans (model_ordinary_iff b))
  cases b
  · exact test.mpr rfl
  · exact (eq_or_eq_neg_of_sq_eq_sq _ (1:ℂ) (sign.trans (one_pow _).symm)).resolve_left
      (fun v => Bool.noConfusion (test.mp v))

end CatLib.RankFive.RepS4
