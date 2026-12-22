/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:23:39 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Condensation
public import CatLib.FusionCategory.SuperWitt.DimensionField
public import CatLib.FusionCategory.Symmetric.TrivializingAlgebra

/-! # Completely anisotropic representatives in the super-Witt group -/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4400
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)

open ClosedSimpleClasses FiniteGroupRepresentations
attribute [local instance] ClosedSimpleClasses.fusionCategory

theorem height_drop (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (proper : ¬ Nonempty (Mon.trivial X.C ≅ Mon.mk A)) :
    ⌊fusionGlobalFPDim (C := (X.condense A h).C) k⌋₊ <
      ⌊fusionGlobalFPDim (C := X.C) k⌋₊ := by
  have d := two_le_fusionFPDim_of_nontrivial_algebra k A h.not_isZero proper
  have e := (eq_div_iff (by positivity : fusionFPDim k A ^ 2 ≠ 0)).mp (condensation_dim X A h)
  have lo := one_le_fusionGlobalFPDim k (X.condense A h).C
  have gap := mul_le_mul_of_nonneg_left (show 4 ≤ fusionFPDim k A ^ 2 by nlinarith)
    (zero_le_one.trans lo)
  rw [e] at gap
  apply Nat.le_floor
  rw [Nat.cast_succ]
  linarith [Nat.floor_le (zero_le_one.trans lo)]

/-- Repeated proper condensation reaches a completely anisotropic
slightly degenerate category in the same class. -/
theorem anisotropic_representative :
    ∃ Y : Model k, classOf X = classOf Y ∧ IsCompletelyAnisotropic k Y.C := by
  induction X using (measure (fun U : Model k => ⌊fusionGlobalFPDim (C := U.C) k⌋₊)).wf.induction with
  | h X ih =>
    by_cases a : IsCompletelyAnisotropic k X.C
    · exact ⟨X,rfl,a⟩
    unfold IsCompletelyAnisotropic at a
    push Not at a
    obtain ⟨A,m,h,n⟩ := a
    obtain ⟨Y,p,q⟩ := ih (X.condense A h) (height_drop X A h (fun e => n.false e.some))
    exact ⟨Y,(condensation X A h).trans p,q⟩

theorem trivial_tannakian [Fintype (SimpleClass X.C)]
    (a : IsCompletelyAnisotropic k X.C)
    (T : ClosedSimpleClasses k X.C) (t : T.Tannakian) : T=⊥ := by
  let := T.inheritedSymmetry t.1
  obtain ⟨G,g,f,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k T.Category).mp
    ((T.tannakian_iff t.1).mp t)
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  let F := E.symm.equiv.functor ⋙ T.property.ι
  let A := (Deequivariantization.algebra F).X
  obtain ⟨e⟩ := a A (Deequivariantization.functionAlgebra_connectedEtale F)
  have d : fusionFPDim k (𝟙_ X.C) = fusionFPDim k A :=
    fusionFPDim_iso k ((Mon.forget X.C).mapIso e)
  let b : Module.Basis G k (functions k G) := Pi.basisFun k G
  have l : fusionFPDim k A = T.fpDim := by
    change fusionFPDim k (F.obj (functions k G)) = fusionGlobalFPDim (C := T.Category) k
    rw [fusionFPDim_map k F (fun V W => (Functor.Monoidal.μIso F V W).symm)
      (Functor.Monoidal.εIso F).symm, fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b,
      fusionGlobalFPDim_equivalence k E.equiv, FiniteGroupRepresentations.globalFPDim]
  rw [fusionFPDim_unit,l] at d
  by_contra n
  have lt := strictMono_fpDim (bot_lt_iff_ne_bot.mpr n)
  rw [bottom_eq_trivial,fpDim_trivial,d] at lt
  exact lt.false

open IntermediateField in
/-- Gannon–Schopieray, Corollary 3.11. -/
theorem dimension_representative :
    ∃ Y : Model k, classOf X = classOf Y ∧ ∀ V : Y.C,
      (fusionFPDim k V : ℂ) ∈ ℚ⟮(fusionGlobalFPDim (C := Y.C) k : ℂ)⟯ := by
  obtain ⟨Y,e,a⟩ := anisotropic_representative X
  let := SimpleClass.fintype k Y.C
  exact ⟨Y,e,Y.base.dimension_mem (trivial_tannakian Y a)⟩

end CatLib.SuperWitt