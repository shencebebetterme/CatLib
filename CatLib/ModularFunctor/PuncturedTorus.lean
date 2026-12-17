/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:36:34 +08:00
-/
module

public import CatLib.Modular.GroupPresentation
public import CatLib.TensorCategory.Ribbon.Vafa.Channels

/-! # The punctured torus representation on a handle block -/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
set_option backward.isDefEq.respectTransparency false

section Projective
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
local notation "G" => (V ≃ₗ[k] V)

/-- Passing to projective automorphisms removes scalar factors in the fourth
power and cubic relations. This does not require a choice of basis. -/
theorem projective_torus (s t : G) (a c : k)
    (four : ∀ x, (s^4) x = a • x) (cube : ∀ x, ((s*t)^3) x = c • (s^2) x) :
    ∃! ρ : SL(2,ℤ) →* G ⧸ Subgroup.center G,
      ρ ModularGroup.S = QuotientGroup.mk' _ s ∧ ρ ModularGroup.T = QuotientGroup.mk' _ t := by
  apply ModularGroupPresentation.existsUnique_hom
  · rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply Subgroup.mem_center_iff.mpr
    intro f
    ext x
    change f ((s ^ 4) x) = (s ^ 4) (f x)
    rw [four, four, map_smul]
  · rw [← map_mul, ← map_pow, ← map_pow, ← mul_inv_eq_one, ← map_inv, ← map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    have h (x : V) : (((s * t)^3 * (s^2)⁻¹ : G) x) = c • x := by
      change ((s*t)^3) ((s^2)⁻¹ x) = c • x
      rw [cube]
      change c • ((s^2) * (s^2)⁻¹ : G) x = _
      rw [mul_inv_cancel]
      rfl
    apply Subgroup.mem_center_iff.mpr
    intro f
    ext x
    change f (((s * t)^3 * (s^2)⁻¹ : G) x) = ((s * t)^3 * (s^2)⁻¹ : G) (f x)
    rw [h, h, map_smul]
end Projective

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

/-- Postcomposition on the block with incoming label `U` and handle `H`. -/
def onBlock (U H : C) : Aut H →* ((U ⟶ H) ≃ₗ[k] (U ⟶ H)) where
  toFun e := {
    toFun f := f ≫ e.asIso.hom
    invFun f := f ≫ e.asIso.inv
    left_inv f := by simp
    right_inv f := by simp
    map_add' f g := by simp
    map_smul' a f := by simp }
  map_one' := by
    ext f
    exact Category.comp_id f
  map_mul' e d := by
    ext f
    exact (Category.assoc f d.asIso.hom e.asIso.hom).symm

variable [IsAlgClosed k] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] [BraidedCategory C] (r : RibbonStructure C)

/-- BK 3.1.17 from 3.1.16. The negative handle twist slides to the incoming
simple by naturality. Its value is the inverse simple twist by Schur's lemma. -/
theorem punctured_torus (U H : C) [Simple U] (s t : Aut H) (c : k)
    (four : (s^4).asIso.hom = r.θ.inv.app H)
    (central : Commute (s^2) t)
    (cube : ((s*t)^3).asIso.hom = c • (s^2).asIso.hom) :
    let S := onBlock k U H s
    let T := onBlock k U H t
    (∀ f, (S^4) f = ((Vafa.twistUnit k r (SimpleClass.of U) : kˣ) : k)⁻¹ • f) ∧
    Commute (S^2) T ∧ (∀ f, ((S*T)^3) f = c • (S^2) f) ∧
    ∃! ρ : SL(2,ℤ) →* ((U ⟶ H) ≃ₗ[k] (U ⟶ H)) ⧸ Subgroup.center _,
      ρ ModularGroup.S = QuotientGroup.mk' _ S ∧ ρ ModularGroup.T = QuotientGroup.mk' _ T := by
  let F := onBlock k U H
  let a : k := Vafa.twistUnit k r (SimpleClass.of U)
  have fourth (f : U ⟶ H) : (F s ^ 4) f = a⁻¹ • f := by
    rw [← map_pow]
    change f ≫ (s^4).asIso.hom = _
    have hn := r.θ.hom.naturality f
    change f ≫ r.θ.hom.app H = r.θ.hom.app U ≫ f at hn
    rw [← Vafa.twist_of_simple k r U] at hn
    have slide : f ≫ r.θ.hom.app H = a • f := by simpa [a] using hn
    have h : a • (f ≫ r.θ.inv.app H) = f := by
      rw [← Linear.smul_comp, ← slide, Category.assoc, Iso.hom_inv_id_app]
      exact Category.comp_id f
    rw [four]
    exact (inv_smul_smul₀ (show a ≠ 0 from (Vafa.twistUnit k r (SimpleClass.of U)).ne_zero)
      (f ≫ r.θ.inv.app H)).symm.trans (congrArg (a⁻¹ • ·) h)
  have cubic (f : U ⟶ H) : ((F s * F t)^3) f = c • (F s ^ 2) f := by
    rw [← map_mul, ← map_pow, ← map_pow]
    change f ≫ ((s*t)^3).asIso.hom = c • (f ≫ (s^2).asIso.hom)
    rw [cube, Linear.comp_smul]
  refine ⟨fourth, ?_, cubic, projective_torus _ _ _ _ fourth cubic⟩
  rw [← map_pow]
  exact central.map F

end CatLib.ModularFunctor
end
