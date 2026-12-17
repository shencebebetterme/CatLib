/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:42:35 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.InductionMultiplicity
public import CatLib.FusionCategory.Equivariant.Classification
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.FusionCategory.Dimension.FiniteSum
public import CatLib.FusionCategory.Grading.SubcategoryLabels
public import Mathlib.GroupTheory.Index

/-! # Frobenius–Perron dimension of an equivariant fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- An object of a fusion subcategory has no multiplicities outside its simple labels. -/
theorem IsTensorSubcategory.fpDim_sum (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {P : ObjectProperty C} (h : IsTensorSubcategory P) {X : C} (x : P X) :
    fusionFPDim k X = ∑ i ∈ Finset.univ.filter (fun i : SimpleClass C => P i.rep),
      (Module.finrank k (i.rep ⟶ X) : ℝ) * fusionFPDim k i.rep := by
  rw [fusionFPDim_sum_simples]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi off
  have zero : Module.finrank k (i.rep ⟶ X) = 0 := by
    by_contra nz
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let := mono_of_nonzero_from_simple hf
    exact off (Finset.mem_filter.mpr ⟨hi,h.of_mono f x⟩)
  rw [zero,Nat.cast_zero,zero_mul]

end CatLib

namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
open Functor.OplaxMonoidal
variable {P : ObjectProperty (EquivariantObject G C)}
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
namespace Triple
variable (T : Triple G C)
variable [Fintype G]
local notation "Ind" => induction G C
variable [CharZero k] [IsAlgClosed k] [Fintype (SimpleClass C)] [Fintype (SimpleClass (EquivariantObject G C))]

omit [CharZero k] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] in
theorem fpDim_induced (A : C) : fusionFPDim k ((Ind).obj A).obj =
    Fintype.card G * fusionFPDim k A := by
  change fusionFPDim k (⨁ orbit G A) = _
  have act_dim (g : G) : fusionFPDim k (orbit G A g) = fusionFPDim k A :=
    fusionFPDim_map k (act C g) (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
      (Functor.Monoidal.εIso _).symm A
  rw [fusionFPDim_biproduct]
  simp only [act_dim,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Fintype (SimpleClass D)] in
theorem fpDim_image {A : C} (a : T.E A) {Y : D} (y : T.objects Y)
    (p : (Ind).obj A ⟶ Y) (i : Y ⟶ (Ind).obj A) [Mono i]
    (e : p ≫ i = T.traceMap (X := (Ind).obj A) (T.induced_mem k a)) :
    fusionFPDim k Y = T.H.index * fusionFPDim k A := by
  have m : (Fintype.card T.H : ℝ) * fusionFPDim k Y.obj = fusionFPDim k ((Ind).obj A).obj := by
    rw [fusionFPDim_sum_simples, fusionFPDim_sum_simples k ((Ind).obj A).obj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← _root_.mul_assoc,← Nat.cast_mul,T.finrank_carrier_image k a y p i e]
  rw [fpDim_induced k,show Fintype.card G = Fintype.card T.H * T.H.index by
    simpa only [Nat.card_eq_fintype_card] using T.H.card_mul_index.symm,
    Nat.cast_mul,_root_.mul_assoc] at m
  have u : fusionFPDim k Y.obj = fusionFPDim k Y :=
    fusionFPDim_map k (forget G C) (fun _ _ => Iso.refl _) (Iso.refl _) Y
  rw [u] at m
  exact mul_left_cancel₀ (by positivity : (Fintype.card T.H : ℝ) ≠ 0) m

/-- Dimension of restricted induction, expanded on the compatible labels. -/
theorem fpDim_restricted {A : C} (a : T.E A) :
    (T.H.index : ℝ) * fusionFPDim k A =
      ∑ i ∈ Finset.univ.filter (fun i : SimpleClass D => T.objects i.rep),
        (Module.finrank k (A ⟶ i.rep.obj) : ℝ) * fusionFPDim k i.rep := by
  obtain ⟨Y,y,p,i,mi,e⟩ := T.traceMap_image k (X := (Ind).obj A) (T.induced_mem k a)
  rw [← T.fpDim_image k a y p i e,(T.objects_tensorSubcategory k).fpDim_sum k y]
  apply Finset.sum_congr rfl
  intro j hj
  rw [T.hom_finrank_image k _ (Z := j.rep) (Finset.mem_filter.mp hj).2 p i e,
    simple_hom_finrank_swap k j.rep,induction_hom_finrank k]

/-- Galindo–Jones, Corollary 4.9(1). -/
theorem fpDim_objects :
    ((T.objects_tensorSubcategory k).simpleClasses (k := k)).fpDim =
      T.H.index * (T.closed.simpleClasses (k := k)).fpDim := by
  rw [ClosedSimpleClasses.fpDim_eq_sum, ClosedSimpleClasses.fpDim_eq_sum]
  let U := Finset.univ.filter (fun i : SimpleClass C => T.E i.rep)
  let V := Finset.univ.filter (fun j : SimpleClass D => T.objects j.rep)
  change ∑ j ∈ V, fusionFPDim k j.rep ^ 2 = (T.H.index : ℝ) * ∑ i ∈ U, fusionFPDim k i.rep ^ 2
  symm
  calc
    _ = ∑ i ∈ U, ∑ j ∈ V, fusionFPDim k j.rep *
        ((Module.finrank k (i.rep ⟶ j.rep.obj) : ℝ) * fusionFPDim k i.rep) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [sq,← _root_.mul_assoc,T.fpDim_restricted k (A := i.rep) (Finset.mem_filter.mp hi).2,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have y : T.objects j.rep := (Finset.mem_filter.mp hj).2
      have u : fusionFPDim k j.rep.obj = fusionFPDim k j.rep :=
        fusionFPDim_map k (forget G C) (fun _ _ => Iso.refl _) (Iso.refl _) j.rep
      rw [← Finset.mul_sum,← T.closed.fpDim_sum k y.choose,u,sq]

end Triple
end CatLib.EquivariantObject
