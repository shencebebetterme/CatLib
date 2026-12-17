/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.Algebra.Torsor.Defs
public import CatLib.FusionCategory.Center.Trace
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # The torsor of ribbon structures (corrected EGNO Remark 8.10.16) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib.RibbonStructure

variable {C : Type*} [Category* C] [MonoidalCategory C]

omit [MonoidalCategory C] in
private theorem id_natural (a : 𝟭 C ⟶ 𝟭 C) {X Y : C} (f : X ⟶ Y) :
    f ≫ a.app Y = a.app X ≫ f := a.naturality f

/-- Tensor compatibility for an automorphism of the identity in component form. -/
theorem component_tensor (a : (𝟭 C ≅ 𝟭 C)) [a.hom.IsMonoidal] (X Y : C) :
    a.hom.app (X ⊗ Y) = a.hom.app X ⊗ₘ a.hom.app Y := by
  simpa using NatTrans.IsMonoidal.tensor (τ := a.hom) X Y

/-- A tensor automorphism of the identity acts on the dual by the mate of its
inverse. This uses naturality at evaluation and the unit constraint. -/
theorem mate_eq_inv_app (a : (𝟭 C ≅ 𝟭 C)) [a.hom.IsMonoidal] (X : C) [HasRightDual X] :
    rightAdjointMate (X := X) (Y := X) (a.hom.app X) = a.inv.app (Xᘁ) := by
  have unit : a.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by simpa using NatTrans.IsMonoidal.unit (τ := a.hom)
  have ev := a.hom.naturality (ε_ X (Xᘁ : C))
  change ε_ X (Xᘁ : C) ≫ a.hom.app _ = a.hom.app _ ≫ ε_ X (Xᘁ : C) at ev
  rw [unit, Category.comp_id, component_tensor, tensorHom_def, Category.assoc] at ev
  simp only [Functor.id_obj] at ev
  have eqcap : (Xᘁ : C) ◁ a.hom.app X ≫ ε_ X (Xᘁ : C) =
      (a.inv.app (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C) := by
    conv => rhs; rw [ev]
    rw [← Category.assoc, ← comp_whiskerRight, a.inv_hom_id_app, id_whiskerRight, Category.id_comp]
  have h := congrArg (tensorRightHomEquiv _ X (Xᘁ : C) _) eqcap
  simpa only [tensorRightHomEquiv_whiskerLeft_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation, Iso.cancel_iso_inv_right] using h

variable [BraidedCategory C] [RigidCategory C]

/-- The componentwise ratio of two ribbon twists. -/
def difference (r s : RibbonStructure C) : (𝟭 C ≅ 𝟭 C) := r.θ.symm ≪≫ s.θ

/-- The double braiding cancels in the ratio of twists. -/
theorem difference_tensor (r s : RibbonStructure C) : (difference r s).hom.IsMonoidal where
  unit := by
    have invunit : r.θ.inv.app (𝟙_ C) = 𝟙 _ := by
      simpa [FusionCenter.twist_tensorUnit r.toBraidingTwist] using r.θ.inv_hom_id_app (𝟙_ C)
    simp [difference, invunit, FusionCenter.twist_tensorUnit s.toBraidingTwist]
  tensor X Y := by
    change 𝟙 _ ≫ (r.θ.inv.app _ ≫ s.θ.hom.app _) = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    simp only [Functor.id_obj] at *
    apply (cancel_epi (r.θ.hom.app (X ⊗ Y))).mp
    rw [r.θ.hom_inv_id_app_assoc, r.tensor, s.tensor, Category.assoc]
    change _ = _ ≫ (r.θ.hom.app X ⊗ₘ r.θ.hom.app Y) ≫
      ((r.θ.inv.app X ≫ s.θ.hom.app X) ⊗ₘ (r.θ.inv.app Y ≫ s.θ.hom.app Y))
    simp [tensorHom_comp_tensorHom]

/-- Ribbon duality makes the ratio of twists its own inverse. -/
theorem difference_selfInverse (r s : RibbonStructure C) :
    (difference r s).hom = (difference r s).inv := by
  let a := difference r s
  let : a.hom.IsMonoidal := difference_tensor r s
  have same (X : C) : a.hom.app (Xᘁ) = a.inv.app (Xᘁ) := by
    rw [← mate_eq_inv_app a X]
    change r.θ.inv.app _ ≫ s.θ.hom.app _ = rightAdjointMate (r.θ.inv.app X ≫ s.θ.hom.app X)
    have ri : rightAdjointMate (r.θ.inv.app X) = r.θ.inv.app (Xᘁ) := by
      apply (cancel_mono (r.θ.hom.app (Xᘁ))).mp
      rw [← r.ribbon X, ← comp_rightAdjointMate, r.θ.hom_inv_id_app, rightAdjointMate_id,
        r.ribbon X, r.θ.inv_hom_id_app]
      rfl
    rw [comp_rightAdjointMate, ri, s.ribbon X]
    exact s.θ.hom.naturality (r.θ.inv.app _)
  ext X
  let : HasRightDual (ᘁX : C) := RightRigidCategory.rightDual (ᘁX : C)
  let i : X ≅ ((ᘁX : C)ᘁ : C) := rightDualIso (inferInstance : ExactPairing (ᘁX : C) X) inferInstance
  apply (cancel_mono i.hom).mp
  change a.hom.app X ≫ i.hom = a.inv.app X ≫ i.hom
  rw [← id_natural a.hom i.hom, ← id_natural a.inv i.hom]
  exact congrArg (fun f : ((ᘁX : C)ᘁ : C) ⟶ ((ᘁX : C)ᘁ : C) => i.hom ≫ f) (same (ᘁX : C))

omit [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] in
/-- For a natural automorphism the equality with its inverse is exactly the
objectwise square condition of corrected Remark 8.10.16. -/
theorem selfInverse_iff_square (a : 𝟭 C ≅ 𝟭 C) :
    a.hom = a.inv ↔ ∀ X : C, a.hom.app X ≫ a.hom.app X = 𝟙 X := by
  constructor
  · intro h X
    conv => lhs; rhs; rw [h]
    exact a.hom_inv_id_app _
  · intro h
    ext X
    apply (cancel_mono (a.hom.app X)).mp
    exact (h X).trans (a.inv_hom_id_app X).symm

/-- Tensor automorphisms of the identity whose square is the identity on every object. -/
def involutiveTensorAut (C : Type*) [Category* C] [MonoidalCategory C] : Subgroup (Aut (𝟭 C)) where
  carrier := {a | a.asIso.hom.IsMonoidal ∧ a.asIso.hom = a.asIso.inv}
  one_mem' := ⟨inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 C))), rfl⟩
  mul_mem' := by
    intro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨inferInstanceAs ((b.asIso.hom ≫ a.asIso.hom).IsMonoidal), ?_⟩
    change b.asIso.hom ≫ a.asIso.hom = a.asIso.inv ≫ b.asIso.inv
    rw [← ea, ← eb]
    ext X
    exact a.asIso.hom.naturality (b.asIso.hom.app X)
  inv_mem' := by
    intro a ⟨ha, ea⟩
    exact ⟨inferInstanceAs (a.asIso.inv.IsMonoidal), ea.symm⟩

/-- The balancing automorphism determines the ribbon structure. -/
theorem ext_twist {r s : RibbonStructure C} (h : r.θ = s.θ) : r = s := by
  obtain ⟨⟨t, ht⟩, hr⟩ := r
  obtain ⟨⟨u, hu⟩, hs⟩ := s
  change t = u at h
  subst u
  rfl

/-- With a chosen ribbon structure, composition of twists identifies the
involutive tensor automorphisms bijectively with all ribbon structures (§8.10.16). -/
def parameterize (r : RibbonStructure C) : ↥(involutiveTensorAut C) ≃ RibbonStructure C where
  toFun a := by
    letI : a.val.asIso.hom.IsMonoidal := a.property.1
    refine ⟨⟨r.θ ≪≫ a.val.asIso, fun X Y => ?_⟩, fun X => ?_⟩
    · change r.θ.hom.app _ ≫ a.val.asIso.hom.app _ = _ ≫ _
      rw [r.tensor, component_tensor, Category.assoc, tensorHom_comp_tensorHom]
      rfl
    · change rightAdjointMate (r.θ.hom.app X ≫ a.val.asIso.hom.app X) =
        r.θ.hom.app _ ≫ a.val.asIso.hom.app _
      rw [comp_rightAdjointMate, mate_eq_inv_app a.val.asIso X, ← a.property.2, r.ribbon X]
      exact r.θ.hom.naturality _
  invFun s := ⟨⟨difference r s⟩, difference_tensor r s, difference_selfInverse r s⟩
  left_inv a := by
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    ext X
    simp [difference]
  right_inv s := by
    apply ext_twist
    apply Iso.ext
    ext X
    simp [difference]

/-- When ribbon structures exist, composition of twists gives the torsor action
of the subgroup specified in the errata. Division takes the ratio of the two twists. -/
instance ribbonTorsor [Nonempty (RibbonStructure C)] : Torsor (involutiveTensorAut C) (RibbonStructure C) where
  smul a r := parameterize r a
  one_smul r := by
    apply ext_twist
    apply Iso.ext
    ext X
    change r.θ.hom.app X ≫ 𝟙 _ = r.θ.hom.app X
    exact Category.comp_id _
  mul_smul a b r := by
    apply ext_twist
    apply Iso.ext
    ext X
    change r.θ.hom.app X ≫ (b.val.asIso.hom.app X ≫ a.val.asIso.hom.app X) =
      (r.θ.hom.app X ≫ b.val.asIso.hom.app X) ≫ a.val.asIso.hom.app X
    exact (Category.assoc _ _ _).symm
  sdiv s r := (parameterize r).symm s
  sdiv_smul' s r := (parameterize r).apply_symm_apply s
  smul_sdiv' a r := (parameterize r).symm_apply_apply a

omit [BraidedCategory C] in
/-- In a multifusion category, testing the square on representatives of the
simple classes suffices. This is the fusion specialization in the erratum. -/
theorem selfInverse_iff_on_simples (k : Type*) [Field k] [Abelian C] [Linear k C]
    [MonoidalPreadditive C] [IsMultifusionCategory k C] (a : (𝟭 C ≅ 𝟭 C)) :
    a.hom = a.inv ↔ ∀ i : SimpleClass C, a.hom.app i.rep ≫ a.hom.app i.rep = 𝟙 _ := by
  constructor
  · intro h i
    conv => lhs; rhs; rw [h]
    exact a.hom_inv_id_app _
  · intro h
    ext X
    apply FusionCenter.hom_ext_from_simple k
    intro i f
    change i.rep ⟶ X at f
    rw [id_natural a.hom f, id_natural a.inv f]
    have eq : a.hom.app i.rep = a.inv.app i.rep := by
      apply (cancel_mono (a.hom.app i.rep)).mp
      rw [h, a.inv_hom_id_app]
    rw [eq]

end CatLib.RibbonStructure
