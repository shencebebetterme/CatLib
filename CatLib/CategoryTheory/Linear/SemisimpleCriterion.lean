/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:15:58 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.InnerInverse
public import CatLib.CategoryTheory.Semisimple.Closure

/-! # From Schur's lemma to a semisimple abelian category

For an inner inverse g of f, split the complementary idempotents on
the two objects. They give a kernel and a cokernel for f. For a mono
or epi the corresponding complement exhibits normality directly.
-/

@[expose] public section
noncomputable section
namespace CatLib.SchurOnIndecomposables
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [Preadditive C] [IsIdempotentComplete C] {X Y : C}
    (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g ≫ f = f)

include h in
theorem kernel_of_inner_inverse : HasKernel f := by
  have e : (f ≫ g) ≫ f ≫ g = f ≫ g := by rw [← Category.assoc, Category.assoc f g f, h]
  obtain ⟨K,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split X _
    (idem_of_id_sub_idem _ e)
  have : Mono i := mono_of_mono_fac ir
  have z : i ≫ f = 0 := by
    have a : (r ≫ i) ≫ f = 0 := by rw [ri, Preadditive.sub_comp, Category.id_comp, Category.assoc, h, sub_self]
    rw [← Category.id_comp (i ≫ f), ← ir, Category.assoc, ← Category.assoc r, a, comp_zero]
  refine ⟨⟨_, KernelFork.IsLimit.ofι' i z ?_⟩⟩
  intro D a ha
  refine ⟨a ≫ r,?_⟩
  rw [Category.assoc, ri, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ha,
    zero_comp, sub_zero]

include h in
theorem cokernel_of_inner_inverse : HasCokernel f := by
  have e : (g ≫ f) ≫ g ≫ f = g ≫ f := by rw [Category.assoc, h]
  obtain ⟨K,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split Y _
    (idem_of_id_sub_idem _ e)
  have : Epi r := epi_of_epi_fac ir
  have z : f ≫ r = 0 := by
    have a : f ≫ r ≫ i = 0 := by rw [ri, Preadditive.comp_sub, Category.comp_id, h, sub_self]
    rw [← Category.comp_id (f ≫ r), ← ir, ← Category.assoc, Category.assoc f r i, a, zero_comp]
  refine ⟨⟨_, CokernelCofork.IsColimit.ofπ' r z ?_⟩⟩
  intro D a ha
  refine ⟨i ≫ a,?_⟩
  rw [← Category.assoc, ri, Preadditive.sub_comp, Category.id_comp, Category.assoc, ha,
    comp_zero, sub_zero]

omit [IsIdempotentComplete C] in
include h in
theorem normal_mono_of_inner_inverse [Mono f] : Nonempty (NormalMono f) := by
  have z : f ≫ (𝟙 Y - g ≫ f) = 0 := by rw [Preadditive.comp_sub, Category.comp_id, h, sub_self]
  refine ⟨⟨Y,_,z, KernelFork.IsLimit.ofι' f z ?_⟩⟩
  intro D a ha
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc] at ha
  exact ⟨a ≫ g, (sub_eq_zero.mp ha).symm⟩

omit [IsIdempotentComplete C] in
include h in
theorem normal_epi_of_inner_inverse [Epi f] : Nonempty (NormalEpi f) := by
  have z : (𝟙 X - f ≫ g) ≫ f = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h, sub_self]
  refine ⟨⟨X,_,z, CokernelCofork.IsColimit.ofπ' f z ?_⟩⟩
  intro D a ha
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc] at ha
  exact ⟨g ≫ a, (sub_eq_zero.mp ha).symm⟩

end

variable (k : Type*) [Field k]

/-- The resulting abelian structure keeps the given addition on morphisms. -/
@[instance_reducible]
def abelian {C : Type*} [Category* C] [Preadditive C] [IsIdempotentComplete C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] [Linear k C]
    [∀ X : C, FiniteDimensional k (X ⟶ X)] (h : SchurOnIndecomposables C) : Abelian C where
  has_kernels := ⟨fun f => (inner_inverse k h f).elim (kernel_of_inner_inverse f)⟩
  has_cokernels := ⟨fun f => (inner_inverse k h f).elim (cokernel_of_inner_inverse f)⟩
  normalMonoOfMono f _ := (inner_inverse k h f).elim (fun g e => normal_mono_of_inner_inverse f g e)
  normalEpiOfEpi f _ := (inner_inverse k h f).elim (fun g e => normal_epi_of_inner_inverse f g e)

section
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [∀ X : C, FiniteDimensional k (X ⟶ X)] (h : SchurOnIndecomposables C)
include k h

theorem simple {X : C} (i : Indecomposable X) : Simple X := by
  constructor
  intro Y f inst
  constructor
  · intro iso z
    apply i.1
    rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id f]
    exact (congrArg (inv f ≫ ·) z).trans comp_zero
  · intro ne
    obtain ⟨g,e⟩ := inner_inverse k h f
    have l : f ≫ g = 𝟙 _ := (cancel_mono f).mp (by rw [Category.assoc, e, Category.id_comp])
    exact iso_of_left_inverse i f ne g l

theorem semisimple (X : C) : IsFiniteSemisimple X := by
  induction X using indecomposable_induction k (C := C) with
  | zero X z =>
    let F : Fin 0 → C := fun _ => X
    have empty : IsZero (⨁ F) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ (fun i => Fin.elim0 i))
    exact ⟨0,F,fun i => Fin.elim0 i,⟨z.iso empty⟩⟩
  | indec X i =>
    have := simple k h i
    exact IsFiniteSemisimple.of_simple X
  | sum _ _ _ e a b => exact (a.biprod b).of_iso e

end
end CatLib.SchurOnIndecomposables
