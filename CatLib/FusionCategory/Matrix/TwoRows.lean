/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:01:05 +08:00
-/
module

public import CatLib.FusionCategory.Matrix.Coherent

/-! # A nonzero unit entry in a two-row recoupling block

Suppose σ fixes a on the right and b on the left. In the block on
(a,a,b) with output b, the pentagon with inputs a,a,σ,b ties the
unit row to the σ row. If they are the only two rows, neither entry
in the column indexed by a can vanish.
-/

@[expose] public section
namespace FusionMat.Coherent

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
    {N : S → S → S → Prop} [∀ i j k, Decidable (N i j k)]
    {F G : S → S → S → S → S → S → K} {e : S}

theorem unit_entry_ne_of_two_rows (h : Coherent N F G e) (σ a b : S)
    (ha : ∀ x, N a σ x ↔ x = a) (hb : ∀ x, N σ b x ↔ x = b)
    (u : N a a e) (v : N a a b) (w : N a b a)
    (rows : ∀ x, N a a x → N x b b → x = e ∨ x = σ) :
    F a a b b e a ≠ 0 := by
  have ha' : F a a σ σ e a ≠ 0 :=
    h.2.2.1.ne_zero h.1 u ((h.2.2.2.2.1 σ σ).2 rfl) (fun x hx _ => (ha x).1 hx)
  have hb' : F a σ b a a b ≠ 0 :=
    h.2.2.1.ne_zero h.1 ((ha a).2 rfl) w (fun x hx _ => (hb x).1 hx)
  intro z
  have p := h.2.1 a a σ b b e σ b a
  rw [z, mul_zero, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)] at p
  · have y := (mul_eq_zero.mp ((mul_eq_zero.mp p.symm).resolve_right hb')).resolve_left ha'
    have c := h.2.2.1.2 a a b b a a
    rw [ite_eq_left ⟨rfl,w,v⟩, Finset.sum_eq_zero] at c
    · exact zero_ne_one c
    intro x _
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨i,j,_⟩ := h.1 _ _ _ _ _ _ hn
    rcases rows x i j with rfl|rfl
    · exact hn z
    · exact hn y
  intro x _ hx
  have t : F a a σ σ e x = 0 :=
    h.1.eq_zero fun h' => hx ((ha x).1 h'.2.2.1)
  rw [t, zero_mul, zero_mul]

end FusionMat.Coherent
