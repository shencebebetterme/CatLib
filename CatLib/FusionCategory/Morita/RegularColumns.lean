/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:25:58 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ActionColumns
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # Algebra homomorphisms from the mixed bimodule Gram matrix

Choose the regular right module of the target algebra as root. Its
internal end is the target algebra itself. This identifies all unital
maps with the root columns in the mixed bimodule problem.
-/

@[expose] public section
noncomputable section

namespace CatLib.MixedGram
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj ModuleInternalHom Limits Matrix
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

open IntegralGram
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (B : Mon C) (sb : IsSeparableAlgebraObject B.X)
    (conn : Module.finrank k (𝟙_ C ⟶ B.X) = 1)

include sb conn in
/-- Identify the internal end of any representative of the regular
module by adjunction and its canonical left action. -/
theorem regular_end_iso {x : RightModules B.X} (u : x ≅ RightModules.regular B.X)
    {H : C} (h : ModuleInternalHom C x x H) : Nonempty (B ≅ endAlgebra h) := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Functor.additive_of_preserves_binary_products (actionRight C x)
  let R := RightModules.regular B.X
  have mult (i : SimpleClass C) : Module.finrank k (i.rep ⟶ H) =
      Module.finrank k (i.rep ⟶ B.X) := by
    rw [(actingHomLinearEquiv k h i.rep).finrank_eq]
    have adj : Module.finrank k (i.rep ⊙ₗ R ⟶ R) = Module.finrank k (i.rep ⟶ B.X) :=
      (LinearAdjunction.homEquiv k (rightModuleMonad B.X).adj i.rep R).finrank_eq.symm
    exact (Linear.homCongr k ((actionLeft _ i.rep).mapIso u) u).finrank_eq.trans adj
  let e := (IsMultifusionCategory.semisimple (k := k) H).isoOfHomDimensions k
    (IsMultifusionCategory.semisimple (k := k) B.X) mult
  let : ModObj B.X R := Bimodule.left (Bimod.regular B)
  let : IsMonHom (Iso.refl B.X).hom := inferInstanceAs (IsMonHom (𝟙 B.X))
  let := ModObj.ofIso (Iso.refl B.X) u.symm
  exact internal_end_iso_of_action k B sb conn h e.symm

variable [IsAlgClosed k] {I : Type*} [DecidableEq I]
    (g : I ≃ SimpleClass (RightModules B.X)) (r : I) (u : (g r).rep ≅ RightModules.regular B.X)
    (A : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (G : Matrix I I ℤ) (gram : ∀ i j, moduleActionMatrix k A.X (g i) (g j) = G i j)

include conn u gram in
/-- The roots of the actual free-module factor count unital maps from
any separable algebra into the connected separable target. -/
theorem regular_hom_factor :
    let _ := RightModules.finiteAbelian k B
    let _ : PreservesFiniteColimits (actionLeft (RightModules B.X) A.X) :=
      (actionLeft_exact A.X).2
    let _ := LeftActionModules.finiteAbelian k A.X sa (RightModules.semisimple_of_fusion k sb)
    let _ := SimpleClass.fintype k (LeftActionModules (RightModules B.X) A.X)
    ∃ M : Matrix I (SimpleClass (LeftActionModules (RightModules B.X) A.X)) ℤ,
      (∀ i j, 0 ≤ M i j) ∧ M * Mᵀ = G ∧ (∀ j, ∃ i, M i j ≠ 0) ∧
      Nonempty ((A ⟶ B) ≃ {j // IsUnitColumn M r j}) := by
  let := RightModules.finiteAbelian k B
  let := SimpleClass.fintype k (RightModules B.X)
  let h := fusionWitness (C := C) k (g r).rep (g r).rep
  obtain ⟨b⟩ := regular_end_iso k B sb conn u h
  obtain ⟨M, pos, eq, dom, ⟨e⟩⟩ :=
    hom_factor k (RightModules.semisimple_of_fusion k sb) g r A sa G gram h
  exact ⟨M, pos, eq, dom, ⟨(Iso.homCongr (Iso.refl A) b).trans e⟩⟩

include conn u gram sa sb in
/-- A version indexed by the mixed rank, suitable for finite Gram tests. -/
theorem regular_indexed_hom_factor :
    ∃ M : Matrix I (Fin (Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)))) ℤ,
      (∀ i j, 0 ≤ M i j) ∧ M * Mᵀ = G ∧ (∀ j, ∃ i, M i j ≠ 0) ∧
      Nonempty ((A ⟶ B) ≃ {j // IsUnitColumn M r j}) := by
  let := RightModules.finiteAbelian k B
  let : PreservesFiniteColimits (actionLeft (RightModules B.X) A.X) :=
    (actionLeft_exact A.X).2
  let := LeftActionModules.finiteAbelian k A.X sa (RightModules.semisimple_of_fusion k sb)
  let J := SimpleClass (LeftActionModules (RightModules B.X) A.X)
  let := SimpleClass.fintype k (LeftActionModules (RightModules B.X) A.X)
  obtain ⟨M, pos, eq, dom, ⟨e⟩⟩ := regular_hom_factor k B sb conn g r u A sa G gram
  let t := Fintype.equivFinOfCardEq (α := J) Nat.card_eq_fintype_card.symm
  let M' := Matrix.of fun i j => M i (t.symm j)
  refine ⟨M', fun i j => pos i _, ?_, fun j => dom _, ?_⟩
  · rw [← eq]
    ext i l
    rw [Matrix.mul_apply, Matrix.mul_apply, ← t.symm.sum_comp]
    rfl
  · have iff (j : J) : IsUnitColumn M r j ↔ IsUnitColumn M' r (t j) := by
      simp only [IsUnitColumn, M', Matrix.of_apply, Equiv.symm_apply_apply]
    exact ⟨e.trans (t.subtypeEquiv iff)⟩

include conn u gram sa sb in
/-- A version indexed by the mixed rank, suitable for finite Gram tests.
The root count equals the number of algebra isomorphisms when the
source is also connected and the two carriers agree. -/
theorem regular_iso_factor
    (ca : Module.finrank k (𝟙_ C ⟶ A.X) = 1) (same : A.X ≅ B.X) :
    ∃ M : Matrix I (Fin (Nat.card (SimpleClass (LeftActionModules (RightModules B.X) A.X)))) ℤ,
      (∀ i j, 0 ≤ M i j) ∧ M * Mᵀ = G ∧ (∀ j, ∃ i, M i j ≠ 0) ∧
      Nonempty ((A ≅ B) ≃ {j // IsUnitColumn M r j}) := by
  obtain ⟨M, pos, eq, dom, ⟨e⟩⟩ := regular_indexed_hom_factor k B sb conn g r u A sa G gram
  exact ⟨M, pos, eq, dom, ⟨(isoHomEquiv k A B sa ca same).trans e⟩⟩

end CatLib.MixedGram
