/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:03:16 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CharacterTranslation
public import CatLib.RepresentationTheory.Projective.CliffordCentralizer

/-! # Homogeneous shifts from invariant scalar constituents

The stabilizer of a projective scalar character supplies nonzero
homogeneous self-intertwiners of the coinduced module. The translation
factor exactly compensates for the change of multiplier under conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Clifford

open Module Subgroup
attribute [local instance] commutantRing
set_option backward.isDefEq.respectTransparency false

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
  {ψ : G → G → kˣ} (X : ProjectiveRep ψ) [Nontrivial X.V]
  (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))
  {A : Subgroup G} [A.Normal] {ρ : A → End k M}
  {χ : A → kˣ} (mul : ∀ a b : A, χ a * χ b = ψ a b * χ (a*b))
  (act : ∀ a, ρ a = (χ a : k) • 1) (g : G) (e : X.characterTranslation mul g = 1)

local notation "W" => coinduced ψ ρ
local notation "B" => commutant (coinducedShift ρ hc)

include hc act e in
/-- Twisted left translation by the inverse preserves the defining
equivariance of a coinduced function. -/
private theorem shift_equivariant (f : W) (a : A) (x : G) :
    ρ a ((ψ g⁻¹ x : k) • f.val (g⁻¹*x)) =
      (ψ a x : k) • (ψ g⁻¹ (a*x) : k) • f.val (g⁻¹*(a*x)) := by
  let b : A := MulAut.conjNormal g⁻¹ a
  have h : (ψ g⁻¹ a : k) / ψ b g⁻¹ * χ b = (χ a : k) := by
    have h := DFunLike.congr_fun e a
    rw [X.characterTranslation_apply, MonoidHom.one_apply] at h
    simpa only [conjugationFactor, b, Units.val_mul, Units.val_div_eq_div_val] using
      congrArg Units.val (div_eq_one.mp h)
  have eq : (b : G) * g⁻¹ = g⁻¹*a := conjugation_push _ _
  calc
    _ = ((ψ g⁻¹ a : k) / ψ b g⁻¹) • (ψ g⁻¹ x : k) • ρ b (f.val (g⁻¹*x)) := by
      rw [map_smul, act, act, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_comm ((ψ g⁻¹ a : k) / ψ b g⁻¹), smul_smul ((ψ g⁻¹ a : k) / ψ b g⁻¹), h]
    _ = _ := by
      rw [f.property, smul_smul (ψ g⁻¹ x : k), ← cocycle_scalar hc, smul_smul, ← mul_assoc,
        div_mul_cancel₀ _ (ψ _ _).ne_zero, ← mul_assoc, eq, cocycle_scalar hc, mul_assoc,
        mul_smul]

include act e in
/-- A stabilizing element of the projective character gives a
nonzero self-intertwiner in its own coset degree. -/
theorem characterShift_mem [Nontrivial (W)] :
    ∃ T : B, grade (QuotientGroup.mk' A g) T ∧ T ≠ 0 := by
  let T : B := by
    refine ⟨{
      toFun := fun f => ⟨fun x => (ψ g⁻¹ x : k) • f.val (g⁻¹*x),
        shift_equivariant X hc mul act g e f⟩
      map_add' := by intro f h; ext x; simp [smul_add]
      map_smul' := by intro c f; ext x; simp [smul_comm c] }, ?_⟩
    apply mem_commutant.mpr
    intro y f
    ext x
    change (ψ x y : k) • (ψ g⁻¹ (x*y) : k) • f.val (g⁻¹*(x*y)) =
      (ψ g⁻¹ x : k) • (ψ (g⁻¹*x) y : k) • f.val (g⁻¹*x*y)
    rw [smul_smul, smul_smul, cocycle_scalar hc, mul_assoc]
  refine ⟨T, ?_, ?_⟩
  · intro s f
    ext x
    simp [cut_apply, T, map_mul]
    split_ifs with a b b
    · rfl
    · exact (b (by rw [a])).elim
    · exact (a (mul_left_cancel b)).elim
    · simp
  · obtain ⟨f, hf⟩ := exists_ne (0 : W)
    intro eq
    apply hf
    ext x
    have h := congrArg (fun D : B => (D.val f).val (g*x)) eq
    change (ψ g⁻¹ (g*x) : k) • f.val (g⁻¹*(g*x)) = 0 at h
    rw [inv_mul_cancel_left] at h
    exact (smul_eq_zero.mp h).resolve_left (ψ _ _).ne_zero

end CatLib.ProjectiveRep.Clifford
