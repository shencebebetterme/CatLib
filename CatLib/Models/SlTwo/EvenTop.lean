/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:20:17 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenFusion
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Intrinsic labels of the odd-level adjoint fusion rule

The number of channels in the square of the simple of weight `2i` is
`min (2i) (k-2i) + 1`. For odd `k` this recovers every weight, with
the parity of the minimum detecting which half of the alcove it lies in.
-/

@[expose] public section
namespace CatLib.SlTwo
open CategoryTheory

theorem even_square_sum (k : ℕ) (i : Fin (k / 2 + 1)) :
    ∑ j, evenTable k i i j = min (2 * i.val) (k - 2 * i.val) + 1 := by
  let x := evenWeight k i
  calc
    _ = ∑ a : Weight k, fusion k x x a := by
      change (∑ j, fusion k x x (evenWeight k j)) = _
      rw [← Finset.sum_map (f := fusion k x x)]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      by_contra h
      exact ha (mem_evenWeight_image.mpr (even_output (show Even x.val by simp [x, evenWeight])
        (show Even x.val by simp [x, evenWeight]) h))
    _ = ∑ a : Weight k, if fusion k x x a = 1 then 1 else 0 :=
      Finset.sum_congr rfl fun a _ => fusion_eq_ite k x x a
    _ = _ := by
      rw [sum_fusion_eq_range k x x (fun _ => (1 : ℕ))]
      simp [x, evenWeight]

theorem even_square_injective {k : ℕ} (odd : k % 2 = 1) :
    Function.Injective (fun i => ∑ j, evenTable k i i j) := by
  intro i j h
  simp only [even_square_sum] at h
  exact Fin.ext (by omega)

variable {k : ℕ} {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]

/-- No compatibility between the two namings needs to be supplied. -/
theorem even_label_map (odd : k % 2 = 1)
    (e : Fin (k / 2 + 1) ≃ SimpleClass C) (f : Fin (k / 2 + 1) ≃ SimpleClass D)
    (h : categoryTable ℂ e = evenTable k) (g : categoryTable ℂ f = evenTable k)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]
    (i : Fin (k / 2 + 1)) : SimpleClass.mapEquivalence E.functor (e i) = f i := by
  let a := e.trans (SimpleClass.equivOfEquivalence E)
  let p := a.trans f.symm
  have hp (j) : f (p j) = a j := f.apply_symm_apply _
  have he : categoryTable ℂ a = evenTable k := (categoryTable_of_equivalence E e).trans h
  have hi : p i = i := by
    apply even_square_injective odd
    change (∑ j, evenTable k (p i) (p i) j) = _
    rw [← p.sum_comp (fun j => evenTable k (p i) (p i) j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← g]
    conv_rhs => rw [← he]
    simp only [categoryTable, hp]
  have eq : f i = a i := (congrArg f hi.symm).trans (hp i)
  exact eq.symm

/-- The induced isomorphism with the numbered target representative. -/
theorem even_label_iso (odd : k % 2 = 1)
    (e : Fin (k / 2 + 1) ≃ SimpleClass C) (f : Fin (k / 2 + 1) ≃ SimpleClass D)
    (h : categoryTable ℂ e = evenTable k) (g : categoryTable ℂ f = evenTable k)
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear ℂ] [E.functor.Monoidal]
    (i : Fin (k / 2 + 1)) : Nonempty (E.functor.obj (e i).rep ≅ (f i).rep) := by
  rw [← even_label_map odd e f h g E i]
  exact ⟨(SimpleClass.mapRepIso E.functor (e i)).symm⟩

end CatLib.SlTwo
