/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:09:24 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.NormalizedComparison
public import CatLib.FusionCategory.Dimension.DualComparisonTrace
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # The categorical dimension of an equivariantization (EGNO 7.21.15)

Normalize the left quantum traces to one on the simple objects of the
original category. The comparison lifts to the equivariantization. Induction
and restriction have transposed multiplicity matrices, and the carrier of
an induced object is the sum of its translates. Summing the two traces
therefore multiplies the global dimension by the order of the group.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.EquivariantObject
open CategoricalGroupAction FusionCenter
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] (G C : Type*) [Group G] [Fintype G] [Category* C]
    [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [NeZero (Fintype.card G : k)]
local notation "E" => EquivariantObject G C

/-- EGNO 7.21.15. Works whenever the group order is invertible in the field,
in particular for every characteristic-zero fusion category in the corrected statement. -/
theorem globalCategoricalDim
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ j : SimpleClass E, j.rep ≅ (doubleDual E).obj j.rep) :
    categoricalDimOfIso k t = (Fintype.card G : k) * categoricalDimOfIso k s := by
  classical
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k E
  obtain ⟨p, norm⟩ := exists_normalized_comparison (C := C) k
  let P := liftNormalizedComparison (G := G) k p norm
  let m (i : SimpleClass C) (j : SimpleClass E) : k := Module.finrank k (i.rep ⟶ j.rep.obj)
  let r (j : SimpleClass E) := dualComparisonTrace k P j.rep (𝟙 _)
  have left (j : SimpleClass E) : quantumDimension k (P.hom.app j.rep) = ∑ i, m i j := by
    rw [← quantumDimension_forget k]
    change quantumDimension k (p.hom.app j.rep.obj) = _
    rw [quantumDimension_natural_sum k p]
    simp only [norm, mul_one, m]
  have right (Y : E) : dualComparisonTrace k P Y (𝟙 _) =
      dualComparisonTrace k p Y.obj (𝟙 _) := by
    rw [dualComparisonTrace_id, dualComparisonTrace_id, ← quantumDimension_forget k, rightAdjointMate_hom]
    rfl
  have mass (i : SimpleClass C) : ∑ j, m i j * r j = (Fintype.card G : k) * squaredNormOfIso k (s i) := by
    let I := (induction G C).obj i.rep
    have mult (j : SimpleClass E) : (Module.finrank k (j.rep ⟶ I) : k) = m i j := by
      exact congrArg ((↑) : ℕ → k) ((hom_induction_finrank k j.rep i.rep).trans
        (simple_hom_finrank_swap k i.rep j.rep.obj).symm)
    have sum := dualComparisonTrace_sum k P I
    simp only [mult] at sum
    rw [show (∑ j, m i j * r j) = dualComparisonTrace k P I (𝟙 _) from sum.symm, right]
    change dualComparisonTrace k p (⨁ orbit G i.rep) (𝟙 _) = _
    rw [cyclicTrace_decomposition k (dualComparisonTrace k p)
      (fun a b => dualComparisonTrace_cyclic k p a b) (Iso.refl (⨁ orbit G i.rep))]
    have term (g : G) : dualComparisonTrace k p (orbit G i.rep g) (𝟙 _) = squaredNormOfIso k (s i) := by
      let F := act C g
      let := simple_obj F i.rep
      have h := squaredNormOfIso_map k F (s i) (p.app (F.obj i.rep))
      rw [squaredNormOfIso_eq k (p.app (F.obj i.rep))] at h
      change quantumDimension k (p.hom.app (F.obj i.rep)) *
        quantumDimension k (rightAdjointMate (p.inv.app (F.obj i.rep))) = _ at h
      rw [norm, one_mul] at h
      rw [dualComparisonTrace_id]
      exact h
    simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [categoricalDimOfIso_independent k t (fun j => P.app j.rep)]
  unfold categoricalDimOfIso
  simp_rw [show ∀ j : SimpleClass E, squaredNormOfIso k (P.app j.rep) = _ from
    fun j => squaredNormOfIso_eq k (P.app j.rep)]
  change (∑ j : SimpleClass E, quantumDimension k (P.hom.app j.rep) * quantumDimension k (rightAdjointMate (P.inv.app j.rep))) = _
  simp_rw [left, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [r, dualComparisonTrace_id] using mass i

end CatLib.EquivariantObject
