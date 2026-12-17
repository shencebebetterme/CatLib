/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:38:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PadWords

/-! # A common set of colors for a finite family of tensors

Reindex each block by the equivalence that inserts zero-multiplicity
colors. This intertwines the product of general linear groups, so the
basis changes found for the whole family work on each original block.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Filter PlacePermutation Reynolds UltraLimit
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

variable {k ι I : Type} [Field k] {U : Ultrafilter ι} {w : AbsoluteValue k ℝ≥0}
    {d : I → ℕ}

namespace Reynolds

variable {J L : Type} [Fintype J] [Fintype L] {D : J → ℕ} {D' : L → ℕ}
    {p q : J → ℕ} {p' q' : L → ℕ}

theorem blockAction_reindex (g : GroupTuple D k) (g' : GroupTuple D' k)
    (x : Mixed D p q k) (x' : Mixed D' p' q' k)
    (e : Words D' p' ≃ Words D p) (f : Words D' q' ≃ Words D q)
    (he : (tensorPower p (matrices g)).submatrix e e = tensorPower p' (matrices g'))
    (hf : (tensorPower q (matrices g⁻¹)).submatrix f f = tensorPower q' (matrices g'⁻¹))
    (hx : x.submatrix e f = x') :
    (blockAction g x).submatrix e f = blockAction g' x' := by
  rw [blockAction,← Matrix.submatrix_mul_equiv _ _ _ f,
    ← Matrix.submatrix_mul_equiv _ _ _ e,he,hf,hx]
  rfl

theorem blockAction_integral {S : Type} {P Q : S → J → ℕ} (g : GroupTuple D k)
    (x : Entry D P Q → k) (hx : ∀ z, w (act P Q g x z) ≤ 1) :
    ∀ s i j, w (blockAction g (part x s) i j) ≤ 1 := by
  intro s i j
  rw [blockAction, matrices_inv]
  exact hx ⟨s,i,j⟩

end Reynolds

namespace LocalTensor
variable {t : Finset I} (A : LocalTensor d k) (h : A.colors ⊆ t)

def padded (h : A.colors ⊆ t) :
    Mixed (d ∘ Subtype.val) (pad A.p t) (pad A.q t) k :=
  A.x.submatrix (padWord d h A.p).symm (padWord d h A.q).symm

def extendGroup (g : GroupTuple (d ∘ (Subtype.val : t → I)) k) : GroupTuple d k :=
  fun i => if e : i ∈ t then g ⟨i,e⟩ else 1

theorem pad_power (h : A.colors ⊆ t) (r : A.colors → ℕ)
    (g : GroupTuple (d ∘ (Subtype.val : t → I)) k) :
    (tensorPower (pad r t) (matrices g)).submatrix (padWord d h r) (padWord d h r) =
    tensorPower r (matrices (d := d ∘ Subtype.val) (fun i => extendGroup g i.val)) := by
  ext a b
  rw [Matrix.submatrix_apply,tensorPower_pad h]
  have eq : (fun i : A.colors => extendGroup g i.val) = fun i => g (inc h i) := by
    funext i
    exact dite_eq_left (h i.property)
  rw [eq]
  rfl

theorem pad_block (h : A.colors ⊆ t)
    (g : GroupTuple (d ∘ (Subtype.val : t → I)) k) :
    (blockAction g (A.padded h)).submatrix (padWord d h A.p) (padWord d h A.q) =
      A.block (extendGroup g) := by
  let v : GroupTuple (d ∘ (Subtype.val : A.colors → I)) k := fun j => extendGroup g j.val
  refine blockAction_reindex g v (A.padded h) A.x (padWord d h A.p) (padWord d h A.q)
    (A.pad_power h A.p g) ?_ ?_
  · have ei : extendGroup g⁻¹ = (extendGroup g)⁻¹ := by
      funext i
      simp only [extendGroup,Pi.inv_apply]
      split <;> simp
    rw [A.pad_power,ei]
    rfl
  · ext i j
    simp only [padded,Matrix.submatrix_apply, Equiv.symm_apply_apply]

variable {S : Type} (X : S → LocalTensor d k) (s : Finset S)

def support := s.biUnion fun j => (X j).colors

omit [Field k] in
theorem sub_support (j : s) : (X j.val).colors ⊆ support X s :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨j,j.property,hi⟩

def packed : Entry (d ∘ (Subtype.val : support X s → I))
    (fun j : s => pad (X j.val).p (support X s))
    (fun j : s => pad (X j.val).q (support X s)) → k :=
  fun z => (X z.1.val).padded (sub_support X s z.1) z.2.1 z.2.2

theorem integral_of_packed (g : GroupTuple (d ∘ (Subtype.val : support X s → I)) k)
    (hg : ∀ z, w (act _ _ g (packed X s) z) ≤ 1) :
    ∀ j ∈ s, (X j).Integral w (extendGroup g) := by
  intro j hj i l
  let h := sub_support X s ⟨j,hj⟩
  rw [← pad_block (X j) h, Matrix.submatrix_apply]
  exact blockAction_integral g (packed X s) hg ⟨j,hj⟩ _ _

end LocalTensor
end CatLib.Frobenius
