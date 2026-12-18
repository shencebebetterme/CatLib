/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:34:40 +08:00
-/
module

public import CatLib.FusionCategory.OddSquarefree.Classification
public import CatLib.FusionCategory.Symmetric.Deligne

/-! # Transparent Tannakian subcategories of odd square-free index -/

@[expose] public section
noncomputable section
namespace CatLib.OddSquarefree
open FusionCenter
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open Deequivariantization FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]

/-- It suffices for the index of a transparent Tannakian subcategory
to be an odd square-free integer. The ambient dimension can be even. -/
theorem symmetrizable_of_index [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
    (central : S ≤ (⊤ : ClosedSimpleClasses k C).centralizer)
    (tan : letI := S.symmetryOfTransparent central
           IsTannakian k S.Category)
    {n : ℕ} (odd : Odd n) (sf : Squarefree n)
    (dim : fusionGlobalFPDim (C := C) k = n * S.fpDim) : OddCrossing.Symmetrizable C := by
  let := S.symmetryOfTransparent central
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  have val : S.fpDim = Nat.card G := by
    rw [fpDim,fusionGlobalFPDim_equivalence k E.equiv,FiniteGroupRepresentations.globalFPDim]
  let F := E.symm.equiv.functor ⋙ S.property.ι
  have t : ∀ V X, Centralizes X (F.obj V) := by
    intro V X
    have h := (property_le_iff ..).mpr central _ (E.symm.equiv.functor.obj V).property
    change (⊤ : ClosedSimpleClasses k C).centralizer.property (F.obj V) at h
    rw [centralizer,centralizerClasses_property,property_top] at h
    exact (h X trivial).symm
  apply of_deequivariantization F t
  let := braidedFusion F t
  apply symmetrizable k odd sf
  rw [dim_modules F t,dim,val,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.card_pos.ne')]

/-- Forgetting the possibly super symmetry in Deligne's theorem gives
a complex linear tensor equivalence with ordinary representations. -/
theorem representation_of_symmetrizable {D : Type*} [Category* D] [BraidedFusionCategory ℂ D]
    (s : OddCrossing.Symmetrizable D) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), fusionGlobalFPDim (C := D) ℂ = Nat.card G ∧
      ∃ e : D ≌ FDRep ℂ G, e.functor.Linear ℂ ∧ e.functor.Additive ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨_,sym,_⟩ := s
  let := sym
  obtain ⟨G,group,finite,u,h,sq,⟨E⟩⟩ := exists_super_rep_equivalence D
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ G
  let : BraidedCategory (FDRep ℂ G) := (Tannaka.representationSymmetry ℂ u h sq).toBraidedCategory
  let : E.equiv.functor.Braided := E.braided
  refine ⟨G,group,inferInstance,?_,E.equiv,E.linear,E.additive,⟨inferInstance⟩⟩
  rw [fusionGlobalFPDim_equivalence ℂ E.equiv,FiniteGroupRepresentations.globalFPDim]

end CatLib.OddSquarefree
