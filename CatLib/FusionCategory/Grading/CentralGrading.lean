/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:27:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralCrossing
public import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra

/-! # Reconstructing a faithful grading from the center (EGNO 9.13.1)

The half-braiding hexagon gives the multiplication law on simple constituents.
Fullness forces surjectivity. Otherwise the indicator of the support subgroup
in the regular representation would yield an extra central map from the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralFiber
open CategoryTheory MonoidalCategory Limits FusionCenter Tannaka
open Functor.LaxMonoidal FiniteGroupRepresentations
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [NeZero (Nat.card G : k)] {C : Type*} [Category* C] [FusionCategory k C]

local notation "U" => 𝟙_ C
local notation "L" => underlying (𝟭 (FDRep k G))

variable {F : FDRep k G ⥤ Center C} [F.Braided] (d : Frame F)
    (sums : ∀ V, IsSumOfTensorUnits (F.obj V).1)

section
omit [NeZero (Nat.card G : k)]

include sums in
theorem cross_product (X Y : C) [Simple X] [Simple Y] (V : FDRep k G) (v : V) :
    d.col V v ▷ (X ⊗ Y) ≫ ((F.obj V).2.β (X ⊗ Y)).hom =
    (λ_ (X ⊗ Y)).hom ≫ (ρ_ (X ⊗ Y)).inv ≫
      (X ⊗ Y) ◁ d.col V (V.ρ (degree X d sums * degree Y d sums)⁻¹ v) := by
  rw [(F.obj V).2.monoidal, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    column_cross X d sums, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    column_cross Y d sums, mul_inv_rev, map_mul]
  rw [← degree_apply X d sums, ← degree_apply Y d sums]
  monoidal

omit [Finite G] [IsAlgClosed k] in
private theorem restrict_column {Z : Center C} {X Y : C} (f : X ⟶ Y) [Mono f]
    (v w : (U) ⟶ Z.1)
    (h : v ▷ Y ≫ (Z.2.β Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ w) :
    v ▷ X ≫ (Z.2.β X).hom = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ w := by
  let := (tensorRightAdjunction (ᘁZ.1) Z.1).isRightAdjoint
  let : Mono (f ▷ Z.1) := (tensorRight Z.1).map_mono f
  apply (cancel_mono (f ▷ Z.1)).mp
  rw [Category.assoc, ← Z.2.naturality, ← Category.assoc, ← whisker_exchange,
    Category.assoc, h, Category.assoc, Category.assoc, whisker_exchange,
    leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc]

include sums in
theorem degree_mul {X Y Z : C} [Simple X] [Simple Y] [Simple Z]
    {f : Z ⟶ X ⊗ Y} (hf : f ≠ 0) :
    degree Z d sums = degree X d sums * degree Y d sums := by
  let := mono_of_nonzero_from_simple hf
  let := Fintype.ofFinite G
  let B := Pi.basisFun k G
  let V := FiniteGroupRepresentations.functions k G
  have h := restrict_column (Z := F.obj V) f _ _ (cross_product d sums X Y V (B 1))
  have e : V.ρ (degree Z d sums)⁻¹ (B 1) =
      V.ρ (degree X d sums * degree Y d sums)⁻¹ (B 1) := by
    rw [degree_apply]
    apply cross_eq
    change _ = ((λ_ Z).hom ≫ (ρ_ Z).inv) ≫ _
    rw [Category.assoc]
    exact h
  change TannakaDuality.FiniteGroup.leftRegular _ (B 1) =
    TannakaDuality.FiniteGroup.leftRegular _ (B 1) at e
  rw [leftRegular_basis k G, leftRegular_basis k G, mul_one, mul_one] at e
  exact inv_injective (B.injective e)

variable [Fintype (SimpleClass C)]

/-- The grading reconstructed from the central embedding and a fiber comparison. -/
def grading : FusionGrading k C G where
  degree i := degree i.rep d sums
  mul_degree i j l h := by
    obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp h
    exact degree_mul d sums hf

variable [F.Full]

omit [Fintype (SimpleClass C)] in
include sums in
theorem fixed_vector (V : FDRep k G) (v : V)
    (h : ∀ i : SimpleClass C, V.ρ (degree i.rep d sums)⁻¹ v = v) :
    ∃ f : 𝟙_ (FDRep k G) ⟶ V, f.hom (1 : k) = v := by
  let m : 𝟙_ (Center C) ⟶ F.obj V :=
    FusionGrading.homOfSimpleComm (k := k) (d.col V v) fun i => by
      rw [column_cross i.rep d sums, ← degree_apply i.rep d sums, h]
      change _ = ((λ_ i.rep).hom ≫ (ρ_ i.rep).inv) ≫ _
      rw [Category.assoc]
  let f := F.preimage ((Functor.Monoidal.εIso F).inv ≫ m)
  have e : ε F ≫ F.map f = m := by
    change (Functor.Monoidal.εIso F).hom ≫ F.map (F.preimage _) = m
    rw [Functor.map_preimage, Iso.hom_inv_id_assoc]
  refine ⟨f, (d.col V).injective ?_⟩
  rw [d.natural, d.unit]
  exact congrArg Center.Hom.f e

include sums in
/-- The full central embedding detects invariant vectors. Applying this
to the indicator of the image gives every degree in `G`. -/
theorem faithful : (grading d sums).IsFaithful := by
  let := Fintype.ofFinite G
  let γ := grading d sums
  let B := fusionPositiveBasis (C := C) k
  let H := (γ.lift B).range
  let V := FiniteGroupRepresentations.functions k G
  let v : G → k := fun g => if g ∈ H then 1 else 0
  have fixed (i : SimpleClass C) : V.ρ (degree i.rep d sums)⁻¹ v = v := by
    have hi : degree i.rep d sums ∈ H := ⟨_, γ.lift_degree B i⟩
    funext g
    change v ((degree i.rep d sums)⁻¹⁻¹ * g) = v g
    rw [inv_inv]
    simp only [v, H.mul_mem_cancel_left hi]
  obtain ⟨f, hf⟩ := fixed_vector d sums V v fixed
  intro g
  have inv := congrArg (fun t => t.hom.hom (1 : k) g) (f.comm g)
  change f.hom (1 : k) g = f.hom (1 : k) (g⁻¹ * g) at inv
  rw [hf, inv_mul_cancel] at inv
  have mem : g ∈ H := by
    by_contra hg
    simp [v, hg] at inv
  obtain ⟨x, hx⟩ := mem
  obtain ⟨i, rfl⟩ := fusionUniversalGrading_faithful k C x
  exact ⟨i, (γ.lift_degree B i).symm.trans hx⟩

end

variable [Fintype (SimpleClass C)] (F : FDRep k G ⥤ Center C) [F.Braided]
  [F.Additive] [F.Linear k] [F.Faithful] [F.Full]

/-- EGNO 9.13.1. A full braided copy of Rep(G) over the trivial
subcategory of C exhibits C as a faithful G-extension. -/
theorem exists_grading (sums : ∀ V, IsSumOfTensorUnits (F.obj V).1) :
    ∃ γ : FusionGrading k C G, γ.IsFaithful := by
  obtain ⟨d⟩ := exists_frame F sums
  exact ⟨grading d sums, faithful d sums⟩

end CatLib.CentralFiber
