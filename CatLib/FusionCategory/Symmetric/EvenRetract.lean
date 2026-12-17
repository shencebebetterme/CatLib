/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:55:58 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.DimensionSignsOver

/-! # The even summand dominates the signed dimension

Split the two complementary projectors of the parity correction.
Cyclicity identifies their traces with the dimensions of their images.
If the original dimension is a natural number, the even part has at
least that dimension, regardless of the size of the odd part.
-/

@[expose] public section
noncomputable section
namespace CatLib.Parity
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

omit [IsAlgClosed k] [CharZero k] in
private theorem dim_retract {X Y : C} (i : Y ⟶ X) (r : X ⟶ Y) (e : i ≫ r = 𝟙 Y) :
    symmetricDimension k Y = ribbonTrace k (symmetricRibbon C) X (r ≫ i) := by
  have cyc := (symmetricRibbon C).trace_cyclic r i
  rw [e] at cyc
  apply congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
  refine Eq.trans ?_ cyc.symm
  apply End.ext
  rw [RibbonStructure.pivotalDimension_eq_closure, RibbonStructure.trace_eq_closure,
    Category.id_comp]

variable [Fintype (SimpleClass C)] (p : Parity C)

omit [SymmetricCategory C] in
/-- An eigenspace for parity is homogeneous for its grading. -/
theorem component_of_eigen {X : C} {g : ℤˣ} (h : p.app X = ((g : ℤ) : k) • 𝟙 X) :
    (p.grading k).component k C g X := by
  rintro i ⟨f,hf⟩
  have e := p.natural f
  rw [h, (p.exists_sign k i).choose_spec, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at e
  exact Units.ext (Int.cast_injective (α := k) (smul_left_injective k hf e.symm))

omit [SymmetricCategory C] in
/-- The image of the even projector lies in the neutral component. -/
theorem even_part (X : C) :
    ∃ (Y : C) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = even k (p.app X) ∧
      (p.grading k).component k C 1 Y := by
  obtain ⟨Y,i,r,ir,ri⟩ := IsIdempotentComplete.idempotents_split X _ (even_even k _ (p.square X))
  have eigY : p.app Y = 𝟙 Y := by
    have e : even k (p.app X) ≫ p.app X = even k (p.app X) := by
      rw [even, Linear.smul_comp, Preadditive.add_comp, Category.id_comp, p.square, add_comm]
    rw [← ri, Category.assoc, p.natural i, ← Category.assoc] at e
    have : IsSplitMono i := IsSplitMono.mk' ⟨r,ir⟩
    have : IsSplitEpi r := IsSplitEpi.mk' ⟨i,ir⟩
    exact (cancel_epi r).mp ((cancel_mono i).mp (by rw [e,Category.comp_id]))
  exact ⟨Y,i,r,ir,ri,p.component_of_eigen k (by simpa using eigY)⟩

/-- The even part of X is a retract of dimension at least dim(X). -/
theorem even_retract (pos : letI := p.koszul k; IsPositiveSymmetricOver k C)
    (X : C) {d : ℕ} (h : symmetricDimension k X = d) :
    ∃ (Y : C) (i : Y ⟶ X) (r : X ⟶ Y) (n : ℕ), i ≫ r = 𝟙 Y ∧
      (p.grading k).component k C 1 Y ∧ symmetricDimension k Y = n ∧ d ≤ n := by
  obtain ⟨Y,i,r,ir,ri,hy⟩ := p.even_part k X
  obtain ⟨Z,j,s,js,sj⟩ := IsIdempotentComplete.idempotents_split X _ (odd_odd k _ (p.square X))
  have eigZ : p.app Z = -𝟙 Z := by
    have e : odd k (p.app X) ≫ p.app X = -odd k (p.app X) := by
      rw [odd, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp, p.square,
        ← smul_neg, neg_sub]
    rw [← sj, Category.assoc, p.natural j, ← Category.assoc] at e
    have : IsSplitMono j := IsSplitMono.mk' ⟨s,js⟩
    have : IsSplitEpi s := IsSplitEpi.mk' ⟨j,js⟩
    exact (cancel_epi s).mp ((cancel_mono j).mp (by rw [e]; simp))
  have hz := p.component_of_eigen k (g := -1) (X := Z) (by simpa using eigZ)
  obtain ⟨n,hn⟩ := p.dimension_neutral k pos hy
  refine ⟨Y,i,r,n,ir,hy,hn,?_⟩
  have neg : ∃ m : ℕ, symmetricDimension k Z = -(m : k) := by
    by_cases z : IsZero Z
    · exact ⟨0, by rw [← ribbonTrace_id_eq_symmetricDimension, z.eq_of_src (𝟙 Z) 0,
        map_zero, Nat.cast_zero, neg_zero]⟩
    obtain ⟨m,_,hm⟩ := p.dimension_odd k pos hz z
    exact ⟨m,hm⟩
  obtain ⟨m,hm⟩ := neg
  have sum : (n : k) + -(m : k) = d := by
    rw [← hn, ← hm, dim_retract k i r ir, dim_retract k j s js, ← map_add, ri, sj,
      even_add_odd, ribbonTrace_id_eq_symmetricDimension, h]
  have eq : d + m = n := by
    rw [← sub_eq_add_neg] at sum
    exact_mod_cast (eq_sub_iff_add_eq.mp sum.symm)
  omega

end CatLib.Parity