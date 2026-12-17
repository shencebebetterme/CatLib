/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:17:08 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.LocalModules
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.TensorCategory.Condensation.FreeTensor

/-! # Invertible objects after condensation

An invertible right module has carrier dimension `FPdim(A)`. If every
simple of at most this dimension is an invertible summand of `A`, then
each such simple induces the regular module. This excludes all nonunit
invertibles, in particular among the local modules.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

private theorem exists_small_summand (X : C) (hX : 0 < fusionFPDim k X) :
    ∃ i : SimpleClass C, fusionFPDim k i.rep ≤ fusionFPDim k X ∧ ∃ f : i.rep ⟶ X, f ≠ 0 := by
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_sum_simples] at hX
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX.ne'
  have pos : 0 < Module.finrank k (i.rep ⟶ X) := by
    exact Nat.pos_of_ne_zero fun z => hi (by rw [z, Nat.cast_zero, zero_mul])
  refine ⟨i, ?_, Module.finrank_pos_iff_exists_ne_zero.mp pos⟩
  rw [fusionFPDim_sum_simples k X]
  have one : (1 : ℝ) ≤ Module.finrank k (i.rep ⟶ X) := by
    exact_mod_cast (show 1 ≤ Module.finrank k (i.rep ⟶ X) from pos)
  exact le_trans (le_mul_of_one_le_left (fusionFPDim_rep_pos k i).le one)
    (Finset.single_le_sum (f := fun j : SimpleClass C =>
      (Module.finrank k (j.rep ⟶ X) : ℝ) * fusionFPDim k j.rep)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (fusionFPDim_rep_pos k j).le) (Finset.mem_univ i))

variable [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
  (small : ∀ i : SimpleClass C, fusionFPDim k i.rep ≤ fusionFPDim k A →
    IsTensorInvertible i.rep ∧ ∃ f : i.rep ⟶ A, f ≠ 0)
include small

/-- If the simples of dimension at most `FPdim(A)` are invertible
summands of `A`, each invertible right module is isomorphic to `A`. -/
theorem RightModules.invertible_unit_of_small_simples :
    letI := h.1.1
    ∀ M : RightModules A, IsTensorInvertible M → Nonempty (M ≅ 𝟙_ (RightModules A)) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let : Simple (𝟙_ (RightModules A)) := FusionCategory.simpleUnit k
  intro M inv
  let : Simple M := inv.simple
  have dim : fusionFPDim k M.A = fusionFPDim k A := by
    have one := fusionFPDim_rep_of_invertible k (SimpleClass.of M)
      (inv.of_iso (SimpleClass.repOfIso M).symm)
    rw [fusionFPDim_iso k (SimpleClass.repOfIso M)] at one
    rw [RightModules.fpDim_carrier k A h, one, mul_one]
  have pos : 0 < fusionFPDim k M.A := by
    rw [dim]
    apply fusionFPDim_pos_of_nonzero k A
    intro z
    let : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => z.eq_of_tgt f g⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans h.2)
  obtain ⟨i, le, f, hf⟩ := exists_small_summand k M.A pos
  obtain ⟨line, g, hg⟩ := small i (le.trans_eq dim)
  let F := (rightModuleMonad A).free
  let : Simple (F.obj i.rep) := (line.map F).simple
  have lift (N : RightModules A) [Simple N] (a : i.rep ⟶ N.A) (ha : a ≠ 0) :
      Nonempty (F.obj i.rep ≅ N) := by
    let e := FusionCenter.adjointHomLinearEquiv k (rightModuleMonad A).adj i.rep N
    have nz : e a ≠ 0 := e.map_ne_zero_iff.mpr ha
    let := isIso_of_hom_simple nz
    exact ⟨asIso (e a)⟩
  exact ⟨(lift M f hf).some.symm ≪≫ (lift (𝟙_ _) g hg).some⟩

/-- Under the same dimension bound, every local invertible module is the unit. -/
theorem LocalModules.invertible_unit_of_small_simples :
    letI := h.1.1
    ∀ M : LocalModules A, IsTensorInvertible M → Nonempty (M ≅ 𝟙_ (LocalModules A)) := by
  let := h.1.1
  intro M inv
  let F := (IsLocalModule A).ι
  obtain ⟨e⟩ := RightModules.invertible_unit_of_small_simples k A h small _ (inv.map F)
  exact ⟨F.preimageIso (e ≪≫ Functor.Monoidal.εIso F)⟩

end CatLib
