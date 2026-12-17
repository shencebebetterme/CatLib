/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:28 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Characters

/-! # Factorization through the invisible sectors

Quotient each group by the radical seen from the other side. The
resulting pairing is nondegenerate without a finiteness assumption.
For finite labels it is a perfect duality.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)

/-- Descend the surface variable through its left radical. -/
def reduceLeft : Table (A ⧸ χ.ker) P := QuotientAddGroup.lift χ.ker χ le_rfl

theorem ker_reduceLeft : (transpose (reduceLeft χ)).ker = (transpose χ).ker := by
  ext p
  rw [mem_kernel, mem_kernel]
  refine ⟨fun h a => h (QuotientAddGroup.mk a), fun h x => ?_⟩
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact h a

/-- The pairing on the two quotient groups `A/ker χ` and `P/ker χᵀ`. -/
def reduced : Table (A ⧸ χ.ker) (P ⧸ (transpose χ).ker) :=
  transpose (QuotientAddGroup.lift (transpose χ).ker (transpose (reduceLeft χ))
    (ker_reduceLeft χ).symm.le)

@[simp] theorem reduced_mk (a : A) (p : P) :
    reduced χ (QuotientAddGroup.mk a) (QuotientAddGroup.mk p) = χ a p := rfl

/-- A pairing descending on representatives is unique. -/
theorem reduced_unique (ψ : Table (A ⧸ χ.ker) (P ⧸ (transpose χ).ker))
    (h : ∀ a p, ψ (QuotientAddGroup.mk a) (QuotientAddGroup.mk p) = χ a p) :
    ψ = reduced χ := by
  apply AddMonoidHom.ext
  intro x
  apply AddChar.ext
  intro y
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective y
  exact h a p

/-- No nonidentity transparent particles or invisible surfaces survive
in the quotient. -/
theorem reduced_nondegenerate : Nondegenerate (reduced χ) := by
  rw [nondegenerate_iff]
  constructor
  · apply le_bot_iff.mp
    intro x hx
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (QuotientAddGroup.eq_zero_iff a).mpr ((mem_kernel χ a).mpr
      (fun p => (mem_kernel _ _).mp hx (QuotientAddGroup.mk p)))
  · apply le_bot_iff.mp
    intro y hy
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact (QuotientAddGroup.eq_zero_iff p).mpr ((mem_kernel (transpose χ) p).mpr
      (fun a => (mem_kernel _ _).mp hy (QuotientAddGroup.mk a)))

/-- The visible surface labels are canonically the characters of the
particle labels modulo transparent particles. -/
def reducedEquiv [Finite A] [Finite P] :
    (A ⧸ χ.ker) ≃+ AddChar (P ⧸ (transpose χ).ker) ℂ := by
  classical
  letI := Fintype.ofFinite (A ⧸ χ.ker)
  letI := Fintype.ofFinite (P ⧸ (transpose χ).ker)
  exact characterEquiv _ (reduced_nondegenerate χ)

end CatLib.TwoCategory.Pairing
