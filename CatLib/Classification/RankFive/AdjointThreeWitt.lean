/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:55:15 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointClasses
public import CatLib.Classification.RankFive.AdjointThreeTwists
public import CatLib.FusionCategory.Witt.PrimitiveFamily

/-! # Witt classes of the level-four adjoint SU(3) rule

Each nontrivial simple generates the entire fusion subcategory. Together
with complete anisotropy, this makes the six braided classes three free
Witt generators and their inverses.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter TensorCategory Witt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section Simple
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable k e = rule)
include h

/-- Every nontrivial product with its dual contains label one, whose
square meets all labels. -/
theorem closed (S : ClosedSimpleClasses k C) :
    S = ClosedSimpleClasses.trivial k ∨ S = ⊤ := by
  have u := laws.simple_labels k e h
  by_cases z : ∀ i, S.mem (e i) → i = 0
  · left
    refine le_antisymm ?_ S.trivial_le
    intro i m
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (congrArg e (z j m)).trans u.1
  push Not at z
  obtain ⟨j,m,n⟩ := z
  have d := S.dual _ m
  rw [← u.2] at d
  have a : categoryTable k e j (RankFive.dual .adjointSU3Level4 j) 1 ≠ 0 := by
    rw [h]
    exact (by decide : ∀ i : Fin 5, i ≠ 0 →
      rule i (RankFive.dual .adjointSU3Level4 i) 1 ≠ 0) j n
  have b := S.mul _ _ _ m d a
  right
  apply top_unique
  intro i _
  obtain ⟨t,rfl⟩ := e.surjective i
  exact S.mul _ _ _ b b (show categoryTable k e 1 1 t ≠ 0 by
    rw [h];exact (by decide : ∀ t, rule 1 1 t ≠ 0) t)

theorem nonpointed : ¬ IsPointedTensorCategory (C:=C) := by
  intro p
  let V := (e 1).rep
  let : Simple (V ⊗ V) := (p V inferInstance).simple_tensor V
  have a : categoryTable k e 1 1 1 = 2 := by rw [h];decide
  have b := (Linear.homCongr k (Iso.refl V) (SimpleClass.repOfIso (V ⊗ V)).symm).finrank_eq
  change Module.finrank k (V ⟶ V ⊗ V) = 2 at a
  rw [b,simpleClass_hom_finrank] at a
  split at a <;> contradiction

end Simple

section Witt
variable {X Y : Witt.Model ℂ} {e : Fin 5 ≃ SimpleClass X.C} {f : Fin 5 ≃ SimpleClass Y.C}
    (h : categoryTable ℂ e = rule) (g : categoryTable ℂ f = rule)
    (r : RibbonStructure X.C) (s : RibbonStructure Y.C)
include h

theorem propertyS : X.PropertyS :=
  ⟨closed h,nonpointed h,RankFive.adjoint_anisotropic ℂ e h X.nd (ribbon h).some⟩

include g r s

theorem witt_eq_iff :
    classOf X = classOf Y ↔ twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3) := by
  rw [(propertyS h).eq_iff (propertyS g),← isBraidedEquivalent_iff_nonempty]
  exact braided_iff h g r s

theorem witt_neg_iff :
    classOf X = -classOf Y ↔ twistScalar ℂ r (e 3) = (twistScalar ℂ s (f 3))⁻¹ := by
  rw [(propertyS h).neg_iff (propertyS g),← isBraidedEquivalent_iff_nonempty]
  exact reversed_iff h g r s

omit g r s in
theorem witt_order : addOrderOf (classOf X) = 0 := by
  obtain ⟨t⟩ := ribbon h
  exact (propertyS h).order_zero
    (mt (witt_neg_iff h h t t).mp (Complex.primitive_ne_inv (by decide) (primitive h t)))

end Witt

namespace WittFamily

def realization (z : RootLabel 7) : RibbonModel :=
  ((ribbon_classification.exists_iff z.val).mp z.property).choose

theorem parameter (z : RootLabel 7) : ribbonInvariant (realization z) = z.val :=
  ((ribbon_classification.exists_iff z.val).mp z.property).choose_spec

def model (z : RootLabel 7) : Witt.Model ℂ := by
  let P := realization z
  let := BraidedFusionCategory.ofExisting ℂ P.C
  exact ofCategory ℂ P.C (nondegenerate P.table_eq)

abbrev labels (z : RootLabel 7) : Fin 5 ≃ SimpleClass (model z).C := (realization z).labels

theorem table (z : RootLabel 7) : categoryTable ℂ (labels z) = rule := (realization z).table_eq

def twist (z : RootLabel 7) : RibbonStructure (model z).C := (realization z).ribbon

theorem orientation (z : RootLabel 7) : twistScalar ℂ (twist z) (labels z 3) = z.val :=
  parameter z

def family : PrimitiveFamily 7 where
  gt := by decide
  model := model
  property z := propertyS (table z)
  equal z w := by
    rw [witt_eq_iff (table z) (table w) (twist z) (twist w),orientation,orientation]
  opposite z w := by
    rw [witt_neg_iff (table z) (table w) (twist z) (twist w),orientation,orientation]

theorem class_eq {X : Witt.Model ℂ} {e : Fin 5 ≃ SimpleClass X.C}
    (h : categoryTable ℂ e = rule) (r : RibbonStructure X.C) :
    classOf X = classOf (family.model ⟨_,primitive h r⟩) := by
  let z : RootLabel 7 := ⟨_,primitive h r⟩
  exact (witt_eq_iff h (table z) r (twist z)).mpr (orientation z).symm

theorem mem {X : Witt.Model ℂ} {e : Fin 5 ≃ SimpleClass X.C}
    (h : categoryTable ℂ e = rule) : classOf X ∈ family.subgroup := by
  rw [class_eq h (ribbon h).some]
  exact family.mem _

/-- Three independent infinite cycles. -/
def coordinates : (Fin 3 → ℤ) ≃+ family.subgroup :=
  (integerVectors ((RootPair.card (by decide : 2 < 7)).trans (by decide : Nat.totient 7 / 2 = 3))
    (by decide)).trans family.coordinates

end WittFamily
end CatLib.AdjointThreeFour
