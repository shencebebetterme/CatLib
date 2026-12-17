/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:52:14 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Branch
public import CatLib.FusionCategory.ModularHeight.Minimum
public import CatLib.FusionCategory.Center.DualMultiplicity

/-! # Powers in a vacuum branch bound the height -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

theorem sum_multiplicity_sq [Fintype (SimpleClass C)] (R : C) :
    ∑ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ R) ^ 2 = Module.finrank ℂ (R ⟶ R) := by
  refine Eq.trans ?_ (hom_finrank_image ℂ (𝟭 C) R R).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sq]
  exact congrArg (Module.finrank ℂ (i.rep ⟶ R) * ·) (simple_hom_finrank_swap ℂ i.rep R)

theorem row_degree (g : (Skeleton C)ˣ) : toSkeleton (row ℂ g).rep = g.val := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  let := (invertibleRepresentative g).simple
  exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso _⟩).trans
    (toSkeleton_fromSkeleton_obj _)

theorem occurs_iff_pos (g : (Skeleton C)ˣ) (R : C) :
    Occurs g R ↔ 0 < Module.finrank ℂ ((row ℂ g).rep ⟶ R) := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  let := (invertibleRepresentative g).simple
  let e : (row ℂ g).rep ≅ (fromSkeleton C).obj g.val := SimpleClass.repOfIso _
  rw [(Linear.homCongr ℂ e (Iso.refl R)).finrank_eq, Module.finrank_pos_iff_exists_ne_zero]
  rfl

/-- Distinct powers are independent contributions to the endomorphism dimension. -/
theorem order_le_end (g : (Skeleton C)ˣ) (R : C) (powers : ∀ n : ℕ, Occurs (g^n) R) :
    orderOf g ≤ Module.finrank ℂ (R ⟶ R) := by
  let := SimpleClass.fintype ℂ C
  let f : Fin (orderOf g) → SimpleClass C := fun n => row ℂ (g ^ n.val)
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    apply pow_injOn_Iio_orderOf i.isLt j.isLt
    apply Units.ext
    rw [← row_degree, ← row_degree (g ^ j.val)]
    exact congrArg (fun x : SimpleClass C => toSkeleton x.rep) he
  rw [← sum_multiplicity_sq]
  calc
    _ = ∑ _ : Fin (orderOf g), 1 := by simp
    _ ≤ ∑ i : Fin (orderOf g), Module.finrank ℂ ((f i).rep ⟶ R) ^ 2 := by
      exact Finset.sum_le_sum fun i _ =>
        Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ ((occurs_iff_pos _ R).mp (powers i.val)).ne')
    _ = ∑ i ∈ Finset.univ.image f, Module.finrank ℂ (i.rep ⟶ R) ^ 2 :=
      (Finset.sum_image (s := Finset.univ) (f := fun i : SimpleClass C =>
        Module.finrank ℂ (i.rep ⟶ R) ^ 2) inj.injOn).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- A constituent realizing the minimum slope gives the bound on the vacuum branch. -/
theorem height_bound {T : Type*} [Category* T] [FusionCategory ℂ T]
    [Fintype (SimpleClass T)] (R : C) {r : ℕ} (ht : pivotalHeight T = r)
    (lift : ∀ p : PivotalStructure T, ∃ g : (Skeleton C)ˣ, slopeOrder p = orderOf (g ^ 2) ∧
      ∀ k : ℕ, Occurs ((g ^ 2)^k) R) :
    2 ^ r ≤ Module.finrank ℂ (R ⟶ R) := by
  obtain ⟨p,hp⟩ := (pivotalHeight_min_order T ht).1
  obtain ⟨g,o,powers⟩ := lift p
  rw [← hp,o]
  exact order_le_end _ R powers

end CatLib.ModularHeight
