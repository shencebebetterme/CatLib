/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:48:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActionTower
public import CatLib.FusionCategory.Center.Trace
public import CatLib.Modular.PositiveTwist
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Rigidity.SimpleDuals
public import CatLib.TensorCategory.AssociatorTwist

/-!
# Ribbon comparison on a tensor generator

The balancing equation propagates equality on one generator to its
powers. Restriction to the simple summands tests equality on all objects.
For a bracket crossing the cup also fixes the square of the generator's
twist scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] {C D : Type*}
    [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Category* D] [FusionCategory k D] [BraidedCategory D]

namespace RibbonStructure
variable (r : RibbonStructure C) (s : RibbonStructure D)

/-- A twist is determined by its component on an object whose tensor
powers contain every simple representative. -/
theorem ext_of_levels (t : RibbonStructure C) {X : C}
    (cover : ∀ i : SimpleClass C, ∃ n, Nonempty (Retract i.rep (ActionLink.level X n)))
    (h : r.θ.hom.app X = t.θ.hom.app X) : r = t := by
  have eq (n : ℕ) : r.θ.hom.app (ActionLink.level X n) = t.θ.hom.app (ActionLink.level X n) := by
    induction n with
    | zero => exact r.tensor.app_unit.trans t.tensor.app_unit.symm
    | succ n ih =>
      rw [show ActionLink.level X (n + 1) = X ⊗ ActionLink.level X n from rfl,
        r.tensor,t.tensor,h,ih]
  apply ext_twist
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple k Y)
  intro i a
  obtain ⟨n,⟨w⟩⟩ := cover i
  apply (cancel_epi w.r).mp
  change w.r ≫ a ≫ r.θ.hom.app Y = w.r ≫ a ≫ t.θ.hom.app Y
  erw [← Category.assoc,← Category.assoc,r.θ.hom.naturality (w.r ≫ a),t.θ.hom.naturality (w.r ≫ a),eq]

variable [IsAlgClosed k] (E : LinearBraidedEquivalence k C D)
    {i : SimpleClass C} {j : SimpleClass D} (u : E.equiv.functor.obj i.rep ≅ j.rep)

include u in
/-- The ribbon equation at a simple object in scalar coordinates. -/
theorem map_at_simple_iff :
    E.equiv.functor.map (r.θ.hom.app i.rep) = s.θ.hom.app (E.equiv.functor.obj i.rep) ↔
      twistScalar k r i = twistScalar k s j := by
  let := BraidedFusionCategory.ofExisting k D
  let : Simple (E.equiv.functor.obj i.rep) := Simple.of_iso u
  erw [← twistScalar_smul_id k r i,E.equiv.functor.map_smul,E.equiv.functor.map_id,
    scalarTwist_iso s u (twistScalar_smul_id k s j).symm]
  exact (smul_left_injective k (id_nonzero (E.equiv.functor.obj i.rep))).eq_iff

include u in
/-- A linear braided equivalence is ribbon precisely when the twists
agree on the chosen simple generator. -/
theorem map_iff_of_levels
    (cover : ∀ a : SimpleClass C, ∃ n, Nonempty (Retract a.rep (ActionLink.level i.rep n))) :
    (∀ X, E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X)) ↔
      twistScalar k r i = twistScalar k s j := by
  rw [← map_at_simple_iff r s E u]
  refine ⟨fun h => h _,fun h => ?_⟩
  have eq : r = s.pullback E.equiv.functor :=
    ext_of_levels r _ cover (E.equiv.functor.map_injective
      (h.trans (s.map_pullback E.equiv.functor i.rep).symm))
  exact fun X => eq.symm ▸ s.map_pullback E.equiv.functor X

end RibbonStructure

namespace ArtinBraid.Kauffman
variable {X : C} [ExactPairing X X] {A z : k}

/-- The vacuum exchange is minus the inverse cube of the bracket parameter. -/
theorem cup_braiding (hA : A ≠ 0)
    (hloop : η_ X X ≫ ε_ X X = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ X X).hom = A • 𝟙 _ + A⁻¹ • (ε_ X X ≫ η_ X X)) :
    η_ X X ≫ (β_ X X).hom = -((A ^ 3)⁻¹) • η_ X X := by
  rw [hβ,Preadditive.comp_add,Linear.comp_smul,Linear.comp_smul,Category.comp_id,
    ← Category.assoc,hloop,Linear.smul_comp,Category.id_comp,smul_smul,← add_smul]
  congr 1
  field_simp
  ring

/-- Balancing and naturality at the cup leave just the sign of the
twist at a nonzero bracket generator undetermined. -/
theorem twist_sign_sq (r : BraidingTwist C) (hX : 𝟙 X ≠ 0) (hA : A ≠ 0)
    (hloop : η_ X X ≫ ε_ X X = (-(A ^ 2) - A⁻¹ ^ 2) • 𝟙 (𝟙_ C))
    (hβ : (β_ X X).hom = A • 𝟙 _ + A⁻¹ • (ε_ X X ≫ η_ X X))
    (t : r.θ.hom.app X = z • 𝟙 X) : (z / A ^ 3) ^ 2 = 1 := by
  have cup := cup_braiding hA hloop hβ
  have n : η_ X X ≫ r.θ.hom.app (X ⊗ X) = r.θ.hom.app (𝟙_ C) ≫ η_ X X :=
    r.θ.hom.naturality (η_ X X)
  erw [r.tensor.app_unit,Category.id_comp,r.tensor.app_tensor,← Category.assoc,cup,
    Linear.smul_comp,← Category.assoc,cup,Linear.smul_comp,t,TensorCategory.Twist.smul_tensorHom,
    TensorCategory.Twist.tensorHom_smul,id_tensorHom_id,Linear.comp_smul,Linear.comp_smul,
    Category.comp_id,smul_smul,smul_smul,smul_smul] at n
  apply smul_left_injective k (FusionCategory.SimpleDuals.coevaluation_ne_zero (Y := X) hX)
  change (z / A ^ 3) ^ 2 • η_ X X = (1 : k) • η_ X X
  rw [one_smul,show (z / A ^ 3) ^ 2 = -(A ^ 3)⁻¹ * -(A ^ 3)⁻¹ * z * z by
    rw [div_eq_mul_inv]; ring]
  exact n

end ArtinBraid.Kauffman
end CatLib
