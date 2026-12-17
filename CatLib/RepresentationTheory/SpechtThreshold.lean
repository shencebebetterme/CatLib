/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:34:46 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtColors
public import CatLib.RepresentationTheory.YoungTail

/-! # The lower bound for the first occurrence of a Specht module

A word in fewer than `depth p` colors misses two boxes in some column.
The transposition of those boxes fixes the word and negates any
column-alternating function. This also excludes repeated colors at
the first possible degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv YoungDiagram
open scoped MonoidAlgebra
variable {n r : ℕ} {p : Nat.Partition n}

namespace Tableau
variable (T : Tableau p)

theorem col_lt (x : Fin n) : T.col x < firstRow p :=
  mem_iff_lt_rowLen.mp ((ofPartition p).up_left_mem (Nat.zero_le (T.row x)) le_rfl (T x).property)

theorem missed_column (s : Finset (Fin n)) (h : s.card < depth p) :
    ∃ a b : Fin n, a ∉ s ∧ b ∉ s ∧ a ≠ b ∧ T.col a = T.col b := by
  let X := ↥(sᶜ)
  let f : X → Fin (firstRow p) := fun i => ⟨T.col i.val,T.col_lt _⟩
  have not_inj : ¬ Function.Injective f := by
    intro inj
    have hc := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at hc
    change Fintype.card ↥(sᶜ) ≤ _ at hc
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at hc
    unfold depth at h
    omega
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp not_inj
  exact ⟨a.val,b.val,Finset.mem_compl.mp a.property,Finset.mem_compl.mp b.property,
    fun h => ne (Subtype.ext h),congrArg Fin.val e⟩

theorem swap_column {a b : Fin n} (eq : T.col a = T.col b) : swap a b ∈ T.columns := by
  intro x
  rcases eq_or_ne x a with rfl | ha
  · rw [swap_apply_left,eq]
  rcases eq_or_ne x b with rfl | hb
  · rw [swap_apply_right,eq]
  rw [swap_apply_of_ne_of_ne ha hb]

end Tableau

variable {k : Type} [Field k] [CharZero k]

def Alternating (T : Tableau p) (v : Colors k n r) : Prop :=
  ∀ (a b : Fin n), a ≠ b → T.col a = T.col b → ∀ x, v (swap a b ∘ x) = - v x

omit [CharZero k] in
theorem alternating_column (T : Tableau p) (v : Colors k n r) :
    Alternating T (colors k n r (T.columnSum k) v) := by
  intro a b ne eq x
  let c : T.columns := ⟨swap a b,T.swap_column eq⟩
  have h := congrArg (colors k n r) (T.mul_columnSum k c)
  rw [map_mul,map_smul] at h
  have he := congrArg (fun f : Module.End k (Colors k n r) => f v x) h
  simp only [Module.End.mul_apply,colors_apply,LinearMap.smul_apply,Pi.smul_apply] at he
  simpa [sign,c,Perm.sign_swap ne] using he

theorem alternating_projector (v : Colors k n r) :
    Alternating (tableau p) (colors k n r (projector k p) v) := by
  unfold projector Tableau.young
  rw [map_smul,map_mul,LinearMap.smul_apply,Module.End.mul_apply]
  intro a b ne eq x
  simp only [Pi.smul_apply, alternating_column _ _ _ _ ne eq,smul_neg]

theorem Alternating.vanish {T : Tableau p} {v : Colors k n r} (alt : Alternating T v)
    (x : Fin r → Fin n) (h : (Finset.univ.image x).card < depth p) : v x = 0 := by
  obtain ⟨a,b,ha,hb,ne,e⟩ := T.missed_column _ h
  have fix : swap a b ∘ x = x := by
    funext i
    exact swap_apply_of_ne_of_ne (fun t => ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,t⟩))
      (fun t => hb (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,t⟩))
  have hv := alt a b ne e x
  rw [fix] at hv
  have hzero : 2 * v x = 0 := by rw [two_mul,← sub_neg_eq_add,← hv,sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

theorem Alternating.injective_support {T : Tableau p} {v : Colors k n r}
    (alt : Alternating T v) (le : r ≤ depth p) (x : Fin r → Fin n) (h : ¬ Function.Injective x) :
    v x = 0 := by
  apply alt.vanish
  have lt : (Finset.univ.image x).card < Finset.univ.card :=
    lt_of_le_of_ne Finset.card_image_le fun e =>
      h (fun _ _ eq => (Finset.card_image_iff.mp e) (Finset.mem_univ _) (Finset.mem_univ _) eq)
  exact lt.trans_le (by simpa using le)

variable (k) in
theorem colors_eq_zero (p : Nat.Partition n) (h : r < depth p) :
    colors k n r (projector k p) = 0 := by
  apply LinearMap.ext
  intro v
  funext x
  exact (alternating_projector (p := p) v).vanish x (Finset.card_image_le.trans_lt (by simpa using h))

theorem joint_ne_zero_le {q : Nat.Partition r} (h : joint k p q ≠ 0) : depth p ≤ r := by
  by_contra! lt
  exact h (by rw [joint,colors_eq_zero k p lt,zero_mul])

end CatLib.Specht
