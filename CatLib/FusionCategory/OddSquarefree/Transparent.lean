/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:10:22 +08:00
-/
module

public import CatLib.FusionCategory.Grading.HallDeequivariantization
public import CatLib.FusionCategory.Grading.TransparentStabilizer
public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.TensorCategory.Crossed.NeutralCenter

/-! # A nontrivial transparent group at odd dimension -/

@[expose] public section
noncomputable section
namespace CatLib.OddSquarefree
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open ClosedSimpleClasses FiniteGroupRepresentations
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option maxHeartbeats 800000
universe w
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]

theorem transparent_group (nd : ¬ IsMugerNondegenerate C) {N : ℕ} (odd : Odd N)
    (dim : fusionGlobalFPDim (C := C) k = N) :
    ∃ (G : Type w) (_ : Group G) (_ : Fintype G),
      1 < Nat.card G ∧ Nat.card G ∣ N ∧
      ∃ (F : FDRep k G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
        (_ : F.Full) (_ : F.Faithful), ∀ V X, Centralizes X (F.obj V) := by
  let := SimpleClass.fintype k C
  let Q := (⊤ : ClosedSimpleClasses k C).centralizer
  have large : 1 < Q.fpDim := by
    have ne : Q ≠ ClosedSimpleClasses.trivial k :=
      mt (isMugerNondegenerate_iff_centralizer_top k).mpr nd
    simpa only [fpDim_trivial] using strictMono_fpDim (lt_of_le_of_ne Q.trivial_le ne.symm)
  let := Q.symmetryOfTransparent le_rfl
  let := SimpleClass.fintype k Q.Category
  obtain ⟨m,hm⟩ := (integral_of_symmetric_over (C := Q.Category) k).isWeaklyIntegral k
  change Q.fpDim = (m : ℝ) at hm
  have pos : 1 < m := by exact_mod_cast (large.trans_eq hm)
  have val : Q.fpDim = (m.toNat : ℝ) := hm.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ m)).symm)
  have dvd : m.toNat ∣ N := by
    apply dvd_of_integral_natCast_div (K := ℝ) (by omega)
    rw [← val,← dim,← fpDim_top]
    exact relativeIndex_integral (le_top : Q ≤ ⊤)
  have tan := isTannakian_of_odd_fpDim_over (C := Q.Category) k val (Odd.of_dvd_nat odd dvd)
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k Q.Category).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  have card : Nat.card G = m.toNat := by
    apply Nat.cast_injective (R := ℝ)
    rw [← val,fpDim,fusionGlobalFPDim_equivalence k E.equiv,FiniteGroupRepresentations.globalFPDim]
  let F := E.symm.equiv.functor ⋙ Q.property.ι
  refine ⟨G,group,inferInstance,by omega,by rwa [card],
    F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  intro V X
  have h := (E.symm.equiv.functor.obj V).property
  change (⊤ : ClosedSimpleClasses k C).centralizer.property (F.obj V) at h
  rw [centralizer,centralizerClasses_property,property_top] at h
  exact (h X True.intro).symm

end CatLib.OddSquarefree
