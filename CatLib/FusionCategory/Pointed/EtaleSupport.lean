/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:24:43 +08:00
-/
module

public import CatLib.FusionCategory.InvertibleSummand
public import CatLib.FusionCategory.CondensableOrder
public import CatLib.FusionCategory.Pointed.Braided.IntrinsicForm
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.GroupTheory.PreMetricReduction

/-! # Invertible support of a connected étale algebra

In any braided fusion category the invertible summands form the kernel
of free induction. They have multiplicity one and trivial self-braiding.
In a pointed category this gives an isotropic subgroup, whose order is the
Frobenius–Perron dimension of the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj BraidedCategory PointedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace IsConnectedEtaleAlgebraObject

section Fusion
variable {k : Type*} [Field k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A)

/-- The group of invertible summands, defined intrinsically as the kernel
of free induction on tensor-invertible classes. -/
def invertibleSupport : Subgroup (Skeleton C)ˣ := by
  let := ha.1.1
  exact (Units.map (Skeleton.monoidHom (rightModuleMonad A).free)).ker

theorem mem_invertibleSupport_iff_free (x : (Skeleton C)ˣ) :
    letI := ha.1.1
    x ∈ ha.invertibleSupport ↔
      Nonempty ((rightModuleMonad A).free.obj (rep x) ≅ 𝟙_ (RightModules A)) := by
  let := ha.1.1
  exact Units.ext_iff.trans toSkeleton_eq_toSkeleton_iff

/-- An invertible object induces the vacuum precisely when it occurs in
the algebra. -/
theorem mem_invertibleSupport (x : (Skeleton C)ˣ) :
    x ∈ ha.invertibleSupport ↔ ∃ j : rep x ⟶ A, j ≠ 0 := by
  let := ha.1.1
  let := RightModules.rigid k A ha.1.2
  let := RightModules.fusion k A ha
  let T := rightModuleMonad A
  let N := 𝟙_ (RightModules A)
  let : Simple N := FusionCategory.simpleUnit k
  let e := FusionCenter.adjointHomLinearEquiv k T.adj (rep x) N
  rw [ha.mem_invertibleSupport_iff_free]
  constructor
  · rintro ⟨f⟩
    refine ⟨e.symm f.hom, e.symm.map_ne_zero_iff.mpr ?_⟩
    intro hz
    exact id_nonzero N (by rw [← f.inv_hom_id, hz, Limits.comp_zero])
  · rintro ⟨j,hj⟩
    let : IsIso (e j) := ha.isIso_free_invertible_summand (invertible x) hj
    exact ⟨asIso (e j)⟩

theorem mem_invertibleSupport_of_iso {x : (Skeleton C)ˣ} {X : C} (e : X ≅ rep x) :
    x ∈ ha.invertibleSupport ↔ ∃ j : X ⟶ A, j ≠ 0 := by
  rw [ha.mem_invertibleSupport]
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e.hom ≫ j, fun z => hj ((cancel_epi e.hom).mp (z.trans Limits.comp_zero.symm))⟩
  · rintro ⟨j,hj⟩
    exact ⟨e.inv ≫ j, fun z => hj ((cancel_epi e.inv).mp (z.trans Limits.comp_zero.symm))⟩

theorem finrank_invertibleSupport (x : (Skeleton C)ˣ) :
    Module.finrank k (rep x ⟶ A) = if x ∈ ha.invertibleSupport then 1 else 0 := by
  split
  · next hx =>
    obtain ⟨j,hj⟩ := (ha.mem_invertibleSupport x).mp hx
    exact (ha.finrank_invertible_summand (invertible x) hj (ρ_ _)).symm.trans ha.2
  · next hx =>
    have z : ∀ j : rep x ⟶ A, j = 0 := fun j =>
      by_contra fun hj => hx ((ha.mem_invertibleSupport x).mpr ⟨j,hj⟩)
    have : Subsingleton (rep x ⟶ A) := ⟨fun a b => (z a).trans (z b).symm⟩
    exact Module.finrank_zero_of_subsingleton

theorem invertibleSupport_mono (hb : IsConnectedEtaleAlgebraObject k B)
    (le : CondensableAlgebraClass.of ha ≤ CondensableAlgebraClass.of hb) :
    ha.invertibleSupport ≤ hb.invertibleSupport := by
  obtain ⟨f,_,hf⟩ := (CondensableAlgebraClass.of_le_of_iff_embedding ha hb).mp le
  intro x hx
  obtain ⟨j,hj⟩ := (ha.mem_invertibleSupport x).mp hx
  exact (hb.mem_invertibleSupport x).mpr
    ⟨j ≫ f, fun z => hj ((cancel_mono f).mp (z.trans Limits.zero_comp.symm))⟩

include ha in
/-- The self-braiding on every invertible summand is the identity, without
a choice of ribbon structure or a positivity hypothesis. -/
theorem self_of_invertible_summand {X : C} (inv : IsTensorInvertible X)
    {j : X ⟶ A} (hj : j ≠ 0) :
    (β_ X X).hom = 𝟙 _ := by
  let := ha.1.1
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (X ⊗ X) := (inv.tensor inv).simple
  let := mono_of_nonzero_from_simple (ha.mul_ne_zero_of_invertible_summand inv hj hj)
  apply (cancel_mono ((j ⊗ₘ j) ≫ μ[A])).mp
  rw [Category.id_comp, ← Category.assoc, ← braiding_naturality, Category.assoc,
    IsCommMonObj.mul_comm]

end Fusion

section Pointed
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [PointedFusionCategory k C] [BraidedCategory C] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A)

theorem invertibleSupport_isIsotropic :
    letI := finiteUnits k C
    (fusionForm k C).IsIsotropic ha.invertibleSupport := by
  let := finiteUnits k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  intro x hx
  obtain ⟨j,hj⟩ := (ha.mem_invertibleSupport x).mp hx
  let : Simple (rep x ⊗ rep x) := ((invertible x).tensor (invertible x)).simple
  apply Units.ext
  apply smul_left_injective k (id_nonzero (rep x ⊗ rep x))
  dsimp only
  rw [← self_fusionForm k C x, ha.self_of_invertible_summand (invertible x) hj, Units.val_one, one_smul]

theorem fpDim_invertibleSupport :
    fusionFPDim k A = Nat.card ha.invertibleSupport := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let := finiteUnits k C
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (Skeleton C)ˣ
  let p := (inferInstance : PointedTensorCategory k C).pointed
  let e := simpleClassEquivTensorUnits p
  rw [fusionFPDim_sum_simples]
  calc
    _ = ∑ x : (Skeleton C)ˣ, if x ∈ ha.invertibleSupport then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv e _ _ (fun i => ?_)
      let a : rep (e i) ≅ i.rep := fromSkeletonToSkeletonIso _
      rw [fusionFPDim_rep_of_invertible k i (p _ inferInstance), _root_.mul_one,
        ← (Linear.homCongr k a (Iso.refl A)).finrank_eq, ha.finrank_invertibleSupport]
      simp
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, _root_.mul_one, Nat.card_eq_fintype_card]
      simp [Fintype.card_subtype]

end Pointed

end IsConnectedEtaleAlgebraObject
end CatLib
