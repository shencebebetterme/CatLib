/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:24:06 +08:00
-/
module

public import CatLib.FusionCategory.Witt.OddLagrangian

/-! # A large Tannakian part of a symmetric fusion category

The neutral part of Deligne's parity grading is Tannakian and has
index at most two. Present it as an actual copy of Rep(G). This is
the reduction to the even part in DGNO, Theorem 4.8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type*) [Category* A] [FusionCategory k A] [SymmetricCategory A]

/-- A symmetric fusion category always contains a Tannakian subcategory
of index one or two, over any algebraically closed field of characteristic zero. -/
theorem exists_representation_of_index_le_two :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (J : FDRep k G ⥤ A),
      Nonempty J.Braided ∧ J.Additive ∧ J.Linear k ∧ J.Full ∧ J.Faithful ∧
      fusionGlobalFPDim (C := A) k ≤ 2 * Nat.card G := by
  let := SimpleClass.fintype k A
  obtain ⟨p,hp⟩ := exists_positive_symmetry_over k A
  let S := (p.grading k).neutralClasses
  have bound : fusionGlobalFPDim (C := A) k ≤ 2 * S.fpDim := by
    rcases (p.grading k).neutral_eq_top_or_twice_fpDim with all | twice
    · rw [show S = ⊤ from all,ClosedSimpleClasses.fpDim_top]
      linarith [one_le_fusionGlobalFPDim k A]
    · exact twice.le
  obtain ⟨G,_,_,⟨e⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp
    (p.neutral_isTannakian_over k hp)
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : RigidCategory (FDRep k G) := FiniteGroupRepresentations.rigid k G
  have dim : S.fpDim = (Nat.card G : ℝ) :=
    (fusionGlobalFPDim_equivalence k e.equiv).trans (FiniteGroupRepresentations.globalFPDim k G)
  let J := e.symm.equiv.functor ⋙ S.property.ι
  exact ⟨G,inferInstance,inferInstance,J,⟨inferInstance⟩,inferInstance,inferInstance,
    inferInstance,inferInstance,dim ▸ bound⟩

end CatLib
