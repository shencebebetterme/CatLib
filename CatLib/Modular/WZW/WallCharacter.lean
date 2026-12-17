/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:49:27 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeFusion
public import CatLib.Modular.WZW.LongestLoop

/-! # Vanishing at the first affine wall

The shifted highest root coordinate is the period when the unshifted
level is exactly `k+1`. The corresponding Weyl alternant therefore
vanishes. For a module at parameter `k` one can test its formal character
against this wall label independently of its highest-vector construction.
The test implies zero pivotal dimension and zero closed-loop operator
on every alcove simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig LieTheory.Affine AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ)
local notation "I" => Fin t.rank

theorem highestRoot_shiftWeight (a : I → ℕ) :
    (t.rootPairing ℝ).root' (t.base ℝ).highestRoot (t.shiftWeight a) =
      (t.level a : ℝ) + ∑ i, (t.comark i : ℝ) := by
  rw [t.highestRoot_apply]
  simp only [← t.dynkinCoordinates_apply, shiftWeight, Equiv.apply_symm_apply,
    Int.cast_add, Int.cast_natCast, Int.cast_one, mul_add, mul_one, Finset.sum_add_distrib,
    level, Nat.cast_sum, Nat.cast_mul]

theorem first_wall (a : I → ℕ) (ha : t.level a = k + 1) :
    (t.rootPairing ℝ).root' (t.base ℝ).highestRoot (t.shiftWeight a) =
      (t.shiftedLevel k : ℝ) := by
  rw [highestRoot_shiftWeight, ha, shiftedLevel, dualCoxeter]
  push_cast
  ring

/-- The reflection in the highest root fixes the shifted wall weight modulo the period. -/
theorem first_wall_stabilizer (a : I → ℕ) (ha : t.level a = k + 1) :
    ∃ w : t.WeylGroup, t.affineRelated k w a a ∧ sign (t.rootPairing ℝ) w = -1 := by
  let P := t.rootPairing ℝ
  let θ := (t.base ℝ).highestRoot
  refine ⟨⟨P.coreflection θ, Subgroup.subset_closure (Set.mem_range_self θ)⟩,
    ?_, sign_reflection P θ⟩
  change (t.shiftedLevel k : ℝ)⁻¹ • ((t.shiftWeight a).val -
    P.coreflection θ (t.shiftWeight a).val) ∈ P.corootSpan ℤ
  rw [P.coreflection_apply, sub_sub_cancel, show P.root' θ (t.shiftWeight a) =
    (t.shiftedLevel k : ℝ) from t.first_wall k a ha, inv_smul_smul₀
    (show (t.shiftedLevel k : ℝ) ≠ 0 by exact_mod_cast (t.shiftedLevel_pos k).ne')]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem character_first_wall (a : I → ℕ) (ha : t.level a = k + 1) :
    t.character k a = 0 := by
  obtain ⟨w,hw,hs⟩ := t.first_wall_stabilizer k a ha
  exact t.character_wall k w a hw hs

variable {X : t.Representations k} {J : Type} [Fintype J]
  (p : WeightBasis (t.quantumDatum k) X J)

/-- The cleared Weyl character identity at an arbitrary dominant label.
The representation and the torus parameter stay at the original level. -/
def HasFormalCharacter (a : I → ℕ) : Prop :=
  (∑ i, t.translatedSum (t.dynkinCoordinates.symm (p.degree i)) (Weight.vacuum t k).shifted) =
    t.translatedSum 0 (t.shiftWeight a)

theorem hasFormalCharacter_alcove (a : Weight t k) :
    t.HasFormalCharacter k p a.val ↔ t.HasWeylCharacter k p a := Iff.rfl

theorem eval_formalCharacter (a : I → ℕ) (h : t.HasFormalCharacter k p a) (b : Weight t k) :
    ∑ i, t.phase k b (t.dynkinCoordinates.symm (p.degree i)) =
      t.shiftedRow k (t.shiftWeight a) b := by
  rw [shiftedRow, eq_div_iff (t.normalizedS_vacuum_ne_zero k b), Finset.sum_mul]
  simp_rw [← t.eval_translatedSum k _ (Weight.vacuum t k) b]
  rw [← Finset.mul_sum, ← map_sum, show _ = _ from h]

theorem sum_first_wall (a : I → ℕ) (ha : t.level a = k + 1)
    (h : t.HasFormalCharacter k p a) (b : Weight t k) :
    ∑ i, t.phase k b (t.dynkinCoordinates.symm (p.degree i)) = 0 := by
  rw [t.eval_formalCharacter k p a h, t.shiftedRow_upper_wall k _ (t.first_wall k a ha),
    Pi.zero_apply]

theorem pivotalDim_first_wall (a : I → ℕ) (ha : t.level a = k + 1)
    (h : t.HasFormalCharacter k p a) : ((t.pivotal k).dim X).asHom.hom.hom (1 : ℂ) = 0 := by
  rw [pivotalDim_weightBasis t k p]
  have e := t.sum_first_wall k p a ha h (Weight.vacuum t k)
  simp only [phase, Weight.shifted_vacuum] at e
  exact e

variable {t k} {Y : t.TypeOneModules k} [Fintype Y.obj.Index]

theorem typeOneDim_first_wall (a : I → ℕ) (ha : t.level a = k + 1)
    (h : t.HasFormalCharacter k Y.obj.p a) :
    ((t.typeOnePivotal k).dim Y).asHom.hom.val.hom.hom (1 : ℂ) = 0 := by
  change ((t.typeOnePivotal k).leftTrace (𝟙 Y)).hom.val.hom.hom (1 : ℂ) = _
  rw [typeOneTrace]
  exact t.pivotalDim_first_wall k Y.obj.p a ha h

theorem LongestAction.loop_first_wall (g : t.LongestAction k) (a : I → ℕ)
    (ha : t.level a = k + 1) (h : t.HasFormalCharacter k Y.obj.p a) (b : Weight t k) :
    (g.loop Y).app b.integrableModule = 0 := by
  rw [g.loop_scalar, t.sum_first_wall k Y.obj.p a ha h, zero_smul]

end CatLib.WZW.DynkinType
