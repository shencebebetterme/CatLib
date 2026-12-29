/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:06:45 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.RibbonIsometry
public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.NumberTheory.GaloisPower

/-! # Conjugating a pointed category

The same automorphism acts on the full diagonal of the braiding.
The dimension character takes values in the rational signs and is fixed.
These two statements identify categorical Galois equivalence with
isometry of conjugate signed metric groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {G H : Type*} [CommGroup G] [CommGroup H]
    {C D : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Category* D] [FusionCategory ℂ D] [BraidedCategory D]
    {x : G → C} (hx : TensorCategory.IsGroupOfSimples x) (r : RibbonStructure C)
    {y : H → D} (hy : TensorCategory.IsGroupOfSimples y) (s : RibbonStructure D)
    {q : G → ℂˣ} {q' : H → ℂˣ}
    (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : ℂ) • 𝟙 _)
    (hq' : ∀ g, (β_ (y g) (y g)).hom = (q' g : ℂ) • 𝟙 _)
    (σ : ℂ ≃+* ℂ)

theorem conjugate_dimensionSign (g : H) :
    let a := dimensionSign ℂ hy s g
    letI := FusionCategory.conjugate (C := D) σ
    dimensionSign ℂ hy s g = a := by
  have u := conjugate_unit_scalar (C := D) σ (s.trace (𝟙 (y g)))
  have w := ribbonTrace_id_eq_pivotalDimension ℂ s (y g)
  have f := map_sq_one σ (dimension_sq ℂ hy s g)
  let := FusionCategory.conjugate (C := D) σ
  exact Units.ext ((ribbonTrace_id_eq_pivotalDimension ℂ s (y g)).symm.trans
    (u.trans ((congrArg σ w).trans f)))

include hq' in
omit [CommGroup H] in
theorem conjugate_self (g : H) :
    letI := FusionCategory.conjugate (C := D) σ
    (β_ (y g) (y g)).hom = σ (q' g) • 𝟙 _ :=
  (hq' g).trans (conjugate_smul σ (q' g : ℂ) (𝟙 (y g ⊗ y g))).symm

include hx hy hq hq'

theorem braided_equivalent_conjugate_iff :
    (letI := FusionCategory.conjugate (C := D) σ
     Nonempty (LinearBraidedEquivalence ℂ C D)) ↔
      ∃ e : G ≃* H, ∀ g, σ (q' (e g)) = q g := by
  have h := conjugate_self hq' σ
  let := FusionCategory.conjugate (C := D) σ
  rw [braided_equivalent_iff_simple_isometry ℂ hx hy hq
    (q' := fun g => Units.map σ.toMonoidHom (q' g)) h]
  exact exists_congr fun _ => forall_congr' fun _ => Units.ext_iff

theorem ribbon_equivalent_conjugate_iff :
    (letI := FusionCategory.conjugate (C := D) σ
     RibbonStructure.EquivalentOver ℂ r s) ↔
      ∃ e : G ≃* H, (∀ g, σ (q' (e g)) = q g) ∧
        ∀ g, dimensionSign ℂ hy s (e g) = dimensionSign ℂ hx r g := by
  have h := conjugate_self hq' σ
  have d := conjugate_dimensionSign hy s σ
  let := FusionCategory.conjugate (C := D) σ
  rw [ribbon_equivalent_iff_isometry ℂ hx r hy s hq
    (q' := fun g => Units.map σ.toMonoidHom (q' g)) h]
  refine exists_congr fun e => and_congr (forall_congr' fun _ => Units.ext_iff) ?_
  exact forall_congr' fun g => eq_iff_eq_cancel_right.mpr (d (e g))

end CatLib.PointedBraiding
