/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:51:40 +08:00
-/
module

public import CatLib.Modular.WZW.KacPeterson
public import CatLib.LieTheory.RootSystem.Weights
import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas

/-! # The two Weyl actions in the Kac–Peterson sum

Mathlib acts on weights by root-pairing automorphisms. The level
quotient instead uses the linear action on coweights. Taking the inverse
of the transpose action identifies the groups. Under the basic form
the shifted vacuum corresponds to the half-sum of positive roots.
-/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.Affine
open RootPairing

variable {ι M V : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
  (P : RootPairing ι ℝ M V)

theorem coweightRange :
    ((Equiv.coweightHom P).domRestrict P.weylGroup).range = (Weyl P).op := by
  rw [P.range_weylGroup_coweightHom, Weyl, Subgroup.op_closure]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_preimage, Function.comp_apply]
  exact exists_congr fun i => MulOpposite.unop_injective.eq_iff.symm

/-- From root-pairing automorphisms to the linear Weyl group on coweights.
Taking an inverse cancels the contravariance of the coweight map. -/
def weylCoweightEquiv : P.weylGroup ≃* Weyl P := by
  let f := (Equiv.coweightHom P).domRestrict P.weylGroup
  let g : P.weylGroup →* Weyl P :=
    { toFun w := ⟨(f w⁻¹).unop, by
        rw [← Subgroup.mem_op, ← coweightRange]
        exact ⟨w⁻¹, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' w v := Subtype.ext (by simp) }
  refine MulEquiv.ofBijective g ⟨?_, ?_⟩
  · intro w v h
    apply inv_injective
    apply Subtype.ext
    apply Equiv.coweightHom_injective P
    exact MulOpposite.unop_injective (congrArg Subtype.val h)
  · rintro ⟨x,hx⟩
    have e : MulOpposite.op x ∈ f.range := by
      rw [show f.range = _ from coweightRange P]
      exact hx
    obtain ⟨w,hw⟩ := e
    refine ⟨w⁻¹, Subtype.ext ?_⟩
    change (f w⁻¹⁻¹).unop = x
    rw [inv_inv, hw, MulOpposite.unop_op]

theorem weylCoweightEquiv_val (w : P.weylGroup) :
    (weylCoweightEquiv P w).val = w.val⁻¹.coweightEquiv := rfl

end CatLib.LieTheory.Affine

namespace CatLib.WZW.DynkinType
open LieTheory.Affine RootPairing
variable (t : DynkinType)

/-- Identify the abstract Weyl group with the one used in the level quotient. -/
abbrev weylEquiv : (t.rootPairing ℝ).weylGroup ≃* t.WeylGroup :=
  weylCoweightEquiv _

theorem weylEquiv_reflection (i : (t.realisation ℝ).idx) :
    (t.weylEquiv (weylGroup.ofIdx (t.rootPairing ℝ) i)).val =
      (t.rootPairing ℝ).coreflection i := by
  rw [weylEquiv, weylCoweightEquiv_val]
  change ((Equiv.reflection (t.rootPairing ℝ) i)⁻¹).coweightEquiv = _
  rw [Equiv.reflection_inv, Equiv.reflection_coweightEquiv]

variable (k : ℕ) [Fintype (t.realisation ℝ).idx]

theorem shifted_vacuum_form (x : Fin t.rank → ℝ) :
    t.levelForm.form (Weight.vacuum t k).shifted x =
      (t.rootPairing ℝ).toLinearMap (LieTheory.weylVector (t.rootPairing ℝ) (t.base ℝ)) x := by
  rw [pi_eq_sum_univ' x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ← dynkinCoordinates_apply, Weight.coordinates_shifted,
    ← t.simple_coroot ℝ i]
  have e := LieTheory.coroot_weylVector (t.rootPairing ℝ) (t.base ℝ) (t.simpleIndex ℝ i).property
  congr 1
  exact (show ((↑((Weight.vacuum t k).val i) + 1 : ℤ) : ℝ) = 1 by simp [Weight.vacuum]).trans e.symm

/-- Equality of the two phase pairings at the Weyl vector. -/
theorem weylEquiv_rho (w : (t.rootPairing ℝ).weylGroup) (x : Fin t.rank → ℝ) :
    t.levelForm.form ((t.weylEquiv w).val (Weight.vacuum t k).shifted) x =
      (t.rootPairing ℝ).toLinearMap
        (w • LieTheory.weylVector (t.rootPairing ℝ) (t.base ℝ)) x := by
  have e := t.levelForm.invariant (t.weylEquiv w) (Weight.vacuum t k).shifted
    ((t.weylEquiv w)⁻¹.val x)
  rw [show (t.weylEquiv w).val ((t.weylEquiv w)⁻¹.val x) = x from
    (t.weylEquiv w).val.apply_symm_apply x] at e
  rw [e, t.shifted_vacuum_form, ← map_inv, weylEquiv, weylCoweightEquiv_val,
    Subgroup.coe_inv, inv_inv]
  exact (congrFun (congrArg DFunLike.coe (RootPairing.Hom.weight_coweight_transpose_apply
    (t.rootPairing ℝ) (t.rootPairing ℝ) x w.val.toHom)) _).symm

end CatLib.WZW.DynkinType
