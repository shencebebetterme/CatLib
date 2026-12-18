/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:57:25 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Dimension.Commuting
public import CatLib.FusionCategory.MugerLattice

/-! # A rank test for a symmetric centralizer -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A self-centralizing object with at least √dim C distinct simple
constituents has a symmetric centralizer. -/
theorem centralizes_of_large_support (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) (Z : C) (sym : Centralizes Z Z)
    {I : Type*} [Fintype I] (a : I ↪ SimpleClass C)
    (mem : ∀ i, ∃ f : (a i).rep ⟶ Z, f ≠ 0)
    (size : fusionGlobalFPDim (C := C) k ≤ (Fintype.card I : ℝ) ^ 2)
    (X Y : C) (cx : Centralizes X Z) (cy : Centralizes Y Z) : Centralizes X Y := by
  let := SimpleClass.fintype k C
  let P : ObjectProperty C := fun W => W = Z
  let T := centralizerClasses k P
  have t (W : C) : T.property W ↔ Centralizes W Z := by
    change (centralizerClasses k P).property W ↔ _
    rw [centralizerClasses_property]
    exact ⟨fun h => h _ rfl,fun h _ e => e ▸ h⟩
  have c (W : C) : T.centralizer.property W ↔ ∀ U, T.property U → Centralizes W U := by
    rw [ClosedSimpleClasses.centralizer,centralizerClasses_property]; rfl
  have sub : T.centralizer ≤ T := by
    apply (ClosedSimpleClasses.property_le_iff ..).mp
    intro W hw
    exact (t W).mpr ((c W).mp hw _ ((t Z).mpr sym))
  have z : T.centralizer.property Z := (c Z).mpr fun U hu => ((t U).mp hu).symm
  have m (i) : T.centralizer.mem (a i) := by
    obtain ⟨f,hf⟩ := mem i
    let := mono_of_nonzero_from_simple hf
    exact (T.centralizer.simple_rep _).mp (T.centralizer.property.prop_of_mono f z)
  have le : (Fintype.card I : ℝ) ≤ T.centralizer.fpDim := by
    rw [ClosedSimpleClasses.fpDim_eq_sum]
    calc
      _ = ∑ _i : I, (1 : ℝ) := by simp
      _ ≤ ∑ i : I, fusionFPDim k (a i).rep ^ 2 :=
        Finset.sum_le_sum fun i _ => one_le_fusionFPDim_sq k _
      _ ≤ _ := by
        rw [← Finset.sum_map (f := fun l => fusionFPDim k l.rep ^ 2) _ a]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,m i⟩
        · exact fun _ _ _ => sq_nonneg _
  have eq : T = T.centralizer := by
    by_contra ne
    have lt := ClosedSimpleClasses.strictMono_fpDim (lt_of_le_of_ne sub (Ne.symm ne))
    have a := mul_lt_mul_of_pos_right lt T.centralizer.fpDim_pos
    rw [T.fpDim_mul_centralizer_of_ambient_nondegenerate nd] at a
    exact (not_lt_of_ge (size.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2)))
      (by simpa only [sq] using a)
  have hx := (t X).mpr cx
  rw [eq] at hx
  exact (c X).mp hx Y ((t Y).mpr cy)

end CatLib.DiagonalBraid
