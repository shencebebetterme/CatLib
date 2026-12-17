/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:37:10 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtThreshold

/-! # Harmonic functions at the first occurrence

Summing a column-alternating function over one position gives zero,
since the remaining positions miss two boxes in some column. This
harmonicity and the vanishing on repeated colors are both preserved
by symmetrizing in the rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv Function
open scoped MonoidAlgebra Classical
variable {k : Type} [Field k] {n r : ℕ} {p : Nat.Partition n}

def Harmonic (v : Colors k n r) : Prop := ∀ (x : Fin r → Fin n) (i : Fin r),
  ∑ a, v (update x i a) = 0

def RowSymmetric (T : Tableau p) (v : Colors k n r) : Prop :=
  ∀ (g : T.rows) (x : Fin r → Fin n), v (g.val ∘ x) = v x

def InjectiveSupport (v : Colors k n r) : Prop :=
  ∀ (x : Fin r → Fin n), ¬ Injective x → v x = 0

theorem Alternating.harmonic [CharZero k] {T : Tableau p} {v : Colors k n r}
    (alt : Alternating T v) (le : r ≤ depth p) : Harmonic v := by
  intro x i
  let s := Finset.univ.erase i
  have h : (s.image x).card < depth p := by
    apply Finset.card_image_le.trans_lt
    have lt := Finset.card_erase_lt_of_mem (Finset.mem_univ i)
    rw [Finset.card_univ,Fintype.card_fin] at lt
    exact lt.trans_le le
  obtain ⟨a,b,ha,hb,ne,col⟩ := T.missed_column _ h
  let σ := swap a b
  have e (c : Fin n) : σ ∘ update x i c = update x i (σ c) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    rw [comp_apply,update_of_ne hj,update_of_ne hj]
    exact swap_apply_of_ne_of_ne
      (fun h => ha (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,h⟩))
      (fun h => hb (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,h⟩))
  have neg : (∑ c, v (update x i c)) = -∑ c, v (update x i c) := by
    conv_lhs => rw [← Equiv.sum_comp σ (fun c => v (update x i c))]
    simp only [← e,σ,alt a b ne col,Finset.sum_neg_distrib]
  exact (mul_eq_zero.mp (show 2 * (∑ c, v (update x i c)) = 0 by
    rw [two_mul,← sub_neg_eq_add,← neg,sub_self])).resolve_left two_ne_zero

variable (T : Tableau p) (v : Colors k n r)

theorem row_apply (x : Fin r → Fin n) :
    colors k n r (T.rowSum k) v x = ∑ g : T.rows, v (g.val.symm ∘ x) := by
  simp only [Tableau.rowSum,map_sum,LinearMap.sum_apply,Finset.sum_apply,colors_apply]

theorem row_symmetric : RowSymmetric T (colors k n r (T.rowSum k) v) := by
  intro g x
  rw [row_apply,row_apply]
  apply Fintype.sum_equiv (Equiv.mulLeft g⁻¹)
  intro u
  change v (u.val.symm ∘ g.val ∘ x) = v ((g.val⁻¹ * u.val).symm ∘ x)
  rfl

theorem row_harmonic (h : Harmonic v) : Harmonic (colors k n r (T.rowSum k) v) := by
  intro x i
  simp only [row_apply,comp_update]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro g _
  exact (Equiv.sum_comp g.val.symm (fun c => v (update (g.val.symm ∘ x) i c))).trans (h _ _)

theorem row_support (h : InjectiveSupport v) : InjectiveSupport (colors k n r (T.rowSum k) v) := by
  intro x hx
  rw [row_apply]
  exact Finset.sum_eq_zero fun g _ => h _ fun inj => hx (fun _ _ e => inj (congrArg g.val.symm e))

end CatLib.Specht
