/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:44:58 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionIndex
public import CatLib.FusionCategory.MugerDoubleCentralizer
public import CatLib.FusionCategory.Dimension.RegularMatrix

/-! # Müger centralizer dimensions in a nondegenerate ambient category

The canonical factorization of the Drinfeld center reduces the unit
multiplicity of relative restriction to intertwiners between opposite
braided sections. The nonzero simple contributions come from the centralizer.
See EGNO, *Tensor Categories*, Theorem 8.21.5.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
namespace CatLib.ClosedSimpleClasses
open FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
local notation "P" => RelativeCenter.positive S.property.ι
local notation "N" => RelativeCenter.negative S.property.ι
local notation "R" => RelativeCenter S.property.ι

/-- Relative maps from a positive simple to a negative object are all the
underlying maps if the source centralizes the testing subcategory, and zero otherwise. -/
theorem sectionHom_finrank (a : SimpleClass C) (Y : C) :
    Module.finrank k ((P).obj a.rep ⟶ (N).obj Y) =
      if S.centralizer.mem a then Module.finrank k (a.rep ⟶ Y) else 0 := by
  by_cases ha : S.centralizer.mem a
  · rw [ite_eq_left ha]
    have h := (S.centralizer.simple_rep a).mpr ha
    rw [centralizer, centralizerClasses_property] at h
    let e : ((P).obj a.rep ⟶ (N).obj Y) ≃ₗ[k] (a.rep ⟶ Y) := {
      toFun g := g.f
      invFun f := ⟨f,fun U => by
        change f ▷ U.obj ≫ (β_ U.obj Y).inv = (β_ a.rep U.obj).hom ≫ U.obj ◁ f
        rw [(centralizes_iff_braiding ..).mp (h U.obj U.property)]
        exact braiding_inv_naturality_left f U.obj⟩
      left_inv _ := RelativeCenter.Hom.ext rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    exact e.finrank_eq
  · rw [ite_eq_right ha]
    by_contra hz
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hz)
    have ne : f.f ≠ 0 := fun e => hf (RelativeCenter.Hom.ext e)
    let := mono_of_nonzero_from_simple (X := a.rep) (Y := Y) ne
    apply ha
    apply (S.centralizer.simple_rep a).mp
    rw [centralizer, centralizerClasses_property]
    exact fun U hu => RelativeCenter.centralizes_of_sectionMono S.property.ι f ⟨U,hu⟩

private theorem relativePair_unitRank (a b : SimpleClass C) :
    Module.finrank k ((P).obj a.rep ⊗ (N).obj b.rep ⟶ 𝟙_ R) =
      if a = fusionDualClass k b ∧ S.centralizer.mem a then 1 else 0 := by
  let n := N
  let : ExactPairing (n.obj b.rep) (n.obj (b.repᘁ : C)) := by
    let := reverseBraiding C
    exact RelativeCenter.positivePairing S.property.ι _ _
  let e := (tensorRightHomLinearEquiv k ((P).obj a.rep) (n.obj b.rep) (n.obj (b.repᘁ : C)) (𝟙_ R)).trans
    (Linear.homCongr k (Iso.refl _) (λ_ (n.obj (b.repᘁ : C))))
  rw [e.finrank_eq, S.sectionHom_finrank]
  let := simple_rightDual k b.rep
  have rank : Module.finrank k (a.rep ⟶ (b.repᘁ : C)) = if a = fusionDualClass k b then 1 else 0 := by
    rw [finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
    rfl
  rw [rank]
  split <;> simp_all

variable [CharZero k]

/-- Müger's FP dimension formula for every fusion subcategory of a nondegenerate
braided fusion category. -/
theorem fpDim_mul_centralizer_of_ambient_nondegenerate (nd : IsMugerNondegenerate C) :
    S.fpDim * S.centralizer.fpDim = fusionGlobalFPDim (C := C) k := by
  let := fusionCategory_center k C
  let := FusionCategory.ofExisting k (Center C)
  let := FiniteAbelianCategory.finite_simples (C := Center C) (k := k)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let F := RelativeCenter.restrict S.property.ι
  let E := Nondegenerate.braidedPairEquiv k nd
  let w (z : SimpleClass (Center C)) :=
    fusionFPDim k z.rep * (Module.finrank k (F.obj z.rep ⟶ 𝟙_ R) : ℝ)
  have entry (a b : SimpleClass C) : w (E (a,b)) =
      if a = fusionDualClass k b ∧ S.centralizer.mem a then fusionFPDim k a.rep * fusionFPDim k b.rep else 0 := by
    let e := Nondegenerate.braidedPairLabelRepIso (K := k) nd a b
    have d : fusionFPDim k (E (a,b)).rep = fusionFPDim k a.rep * fusionFPDim k b.rep :=
      (fpDim_center_underlying _).symm.trans ((fusionFPDim_iso k ((Center.forget C).mapIso e)).trans
        (fusionFPDim_tensor k a.rep b.rep))
    have z := (Linear.homCongr k (F.mapIso e) (Iso.refl (𝟙_ R))).finrank_eq
    change Module.finrank k (F.obj (E (a,b)).rep ⟶ 𝟙_ R) = Module.finrank k ((P).obj a.rep ⊗ (N).obj b.rep ⟶ 𝟙_ R) at z
    dsimp only [w]
    rw [d, z, S.relativePair_unitRank]
    split <;> simp
  have value : regularHomWeight k F (𝟙_ R) = S.centralizer.fpDim := by
    change ∑ z, w z = _
    rw [← E.sum_comp w, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [entry]
    have inner (b : SimpleClass C) : (∑ a : SimpleClass C, if a = fusionDualClass k b ∧ S.centralizer.mem a
        then fusionFPDim k a.rep * fusionFPDim k b.rep else 0) =
        if S.centralizer.mem b then fusionFPDim k b.rep ^ 2 else 0 := by
      rw [Finset.sum_eq_single (fusionDualClass k b)]
      · have hb : S.centralizer.mem (fusionDualClass k b) ↔ S.centralizer.mem b := by
          refine ⟨fun h => ?_, S.centralizer.dual b⟩
          simpa only [fusionDualClass_involutive k b] using S.centralizer.dual _ h
        simp [hb, fpDim_dualClass, sq]
      · intro a _ h
        simp [h]
      · simp
    simp_rw [inner]
    rw [S.centralizer.fpDim_eq_sum, Finset.sum_filter]
  exact (congrArg (S.fpDim * ·) value.symm).trans (fpDim_mul_restrictionWeight S)

end CatLib.ClosedSimpleClasses
