/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:37:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTensor

/-! # Extending words by empty sets of slots

Extending the list of colors preserves every entry of the tensor
power matrix. A newly introduced color contributes an empty product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Filter PlacePermutation Reynolds UltraLimit
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι I : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {d : I → ℕ}

namespace LocalTensor
variable {s t : Finset I} (h : s ⊆ t) (r : s → ℕ)

def pad (t : Finset I) (j : t) : ℕ := if e : j.val ∈ s then r ⟨j.val,e⟩ else 0

abbrev inc (h : s ⊆ t) (i : s) : t := ⟨i,h i.property⟩

theorem pad_inc (i : s) : pad r t (inc h i) = r i := by simp [pad]

def extendWord (t : Finset I) (x : Words (d ∘ Subtype.val) r) :
    Words (d ∘ Subtype.val) (pad r t) := fun j l =>
  if e : j.val ∈ s then x ⟨j.val,e⟩ (Fin.cast (by simp [pad,e]) l)
  else Fin.elim0 (Fin.cast (by simp [pad,e]) l)

theorem extend_in (x : Words (d ∘ Subtype.val) r) (i : s)
    (j : Fin (pad r t (inc h i))) :
    extendWord r t x (inc h i) j = x i (Fin.cast (pad_inc h r i) j) := by
  simp only [extendWord,inc,dite_eq_left i.property]

def padWord (d : I → ℕ) (h : s ⊆ t) (r : s → ℕ) :
    Words (d ∘ Subtype.val) r ≃ Words (d ∘ Subtype.val) (pad r t) where
  toFun := extendWord r t
  invFun x i l := x (inc h i) (Fin.cast (pad_inc h r i).symm l)
  left_inv x := by
    funext i j
    exact extend_in h r x i _
  right_inv x := by
    funext j l
    by_cases e : j.val ∈ s
    · let i : s := ⟨j.val,e⟩
      exact extend_in h r (d := d) (fun i l => x (inc h i) (Fin.cast (pad_inc h r i).symm l)) i l
    · exact Fin.elim0 (Fin.cast (by simp [pad,e]) l)

theorem tensorPower_pad (g : Matrices (d ∘ (Subtype.val : t → I)) k)
    (a b : Words (d ∘ Subtype.val) r) :
    tensorPower (pad r t) g (padWord d h r a) (padWord d h r b) =
      tensorPower r (d := d ∘ Subtype.val) (fun i => g (inc h i)) a b := by
  simp only [tensorPower,Matrix.of_apply]
  symm
  refine Fintype.prod_of_injective (inc h) (fun _ _ e => Subtype.ext (congrArg (Subtype.val : t → I) e))
    _ _ ?_ ?_
  · intro j hj
    have he : j.val ∉ s := fun h' => hj ⟨⟨j.val,h'⟩,rfl⟩
    apply Finset.prod_eq_one
    intro l _
    exact Fin.elim0 (Fin.cast (by simp [pad,he]) l)
  · intro i
    symm
    apply Fintype.prod_equiv (finCongr (pad_inc h r i))
    intro j
    simp only [padWord,Equiv.coe_fn_mk,extend_in]
    rfl

end LocalTensor
end CatLib.Frobenius
