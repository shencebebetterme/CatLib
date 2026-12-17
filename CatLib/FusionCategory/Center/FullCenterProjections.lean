/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:48:14 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterBlocks
public import CatLib.FusionCategory.FactorProjection
public import CatLib.TensorCategory.Module.CanonicalDimension

/-! # The underlying algebra of the full center as a product of internal Ends -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open scoped MonoidalLeftAction MonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "Z" => Sigma.fst P.obj

open MonoidalPreadditive
variable [Fintype (SimpleClass (RightModules A))]
  {H : SimpleClass (RightModules A) → C}
  (r : ∀ i : SimpleClass (RightModules A), ModuleInternalHom C i.rep i.rep (H i))

variable [Nonempty (SimpleClass (RightModules A))]
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) («M» := RightModules A))


abbrev underlyingAlgebra := (Center.forget C).mapMon.obj (Mon.mk P.obj)

def inclusion (i : SimpleClass (RightModules A)) : H i ⟶ P.obj.1 :=
  letI := P.joint_isIso r ss irr
  biproduct.ι H i ≫ inv (P.joint r)

@[reassoc] theorem inclusion_joint (i : SimpleClass (RightModules A)) :
    P.inclusion r ss irr i ≫ P.joint r = biproduct.ι H i := by
  let := P.joint_isIso r ss irr
  simp [inclusion]

theorem inclusion_component (i : SimpleClass (RightModules A)) :
    P.inclusion r ss irr i ≫ P.component (r i) = 𝟙 _ := by
  rw [← P.joint_π r,← Category.assoc,inclusion_joint,biproduct.ι_π_self]

theorem inclusion_other {i j : SimpleClass (RightModules A)} (h : i ≠ j) :
    P.inclusion r ss irr i ≫ P.component (r j) = 0 := by
  rw [← P.joint_π r,← Category.assoc,inclusion_joint,biproduct.ι_π_ne _ h]

theorem sum_projections :
    ∑ i, P.component (r i) ≫ P.inclusion r ss irr i = 𝟙 _ := by
  let := P.joint_isIso r ss irr
  apply (cancel_mono (P.joint r)).mp
  apply biproduct.hom_ext
  intro i
  simp only [Preadditive.sum_comp,Category.assoc,
    Category.id_comp,joint_π]
  rw [Finset.sum_eq_single i]
  · rw [inclusion_component,Category.comp_id]
  · intro j _ h
    rw [P.inclusion_other r ss irr h,comp_zero]
  · simp

def block (i : SimpleClass (RightModules A)) : AlgebraBlock (P.componentHom (r i)) where
  ι := P.inclusion r ss irr i
  section_π := P.inclusion_component r ss irr i
  projection := by
    let := P.joint_isIso r ss irr
    apply (cancel_mono (P.joint r)).mp
    apply biproduct.hom_ext
    intro j
    let V := P.underlyingAlgebra.X
    let u := η[(endAlgebra (r i)).X] ≫ P.inclusion r ss irr i
    let f := (P.componentHom (r j)).hom
    have mul : μ[V] ≫ f = (f ⊗ₘ f) ≫ μ[(endAlgebra (r j)).X] :=
      IsMonHom.mul_hom (P.componentHom (r j)).hom
    simp only [Category.assoc,joint_π]
    change u ▷ V ≫ μ[V] ≫ f =
      (λ_ V).hom ≫ P.component (r i) ≫ P.inclusion r ss irr i ≫ f
    rw [mul,← Category.assoc,whiskerRight_comp_tensorHom,MonoidalCategory.tensorHom_def',
      Category.assoc]
    change (𝟙_ C) ◁ P.component (r j) ≫
      ((η[(endAlgebra (r i)).X] ≫ P.inclusion r ss irr i) ≫ P.component (r j)) ▷ H j ≫
        μ[(endAlgebra (r j)).X] = (λ_ V).hom ≫ _ ≫ _ ≫ P.component (r j)
    by_cases e : i = j
    · subst j
      rw [Category.assoc,inclusion_component]
      simp only [Category.comp_id]
      erw [Category.comp_id η[(endAlgebra (r i)).X], MonObj.one_mul (endAlgebra (r i)).X,
        leftUnitor_naturality]
      rfl
    · rw [Category.assoc,P.inclusion_other r ss irr e,comp_zero,zero_whiskerRight,
        zero_comp,comp_zero,comp_zero,comp_zero]

end CatLib.FullCenter
