/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:11:09 +08:00
-/
module

public import CatLib.FusionCategory.Morita.LeftEndAction

/-! # The relative product for a given left module -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.LeftEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : C} [ModObj A M]
local notation "R" => dualOfLeft A M
local notation "J" => (Mᘁ : C)
local notation "D" => ((Mᘁ : C)ᘁ : C)
local notation "μM" => ModObj.smul (M := A) (X := M)
variable {H : C} (a : ModuleInternalHom C (dualOfLeft A M) (dualOfLeft A M) H)
set_option quotPrecheck false
local notation "T" => relativeTensor (R).action (N := M)
local notation "πM" => relativeTensor.π (R).action (N := M)

def embed (p : PivotalStructure C) : H ⟶ (J) ⊗ M :=
  MatrixEnd.inc a ≫ (J) ◁ p.iso.inv.app M

def project : (J) ⊗ M ⟶ H := (J) ◁ p.iso.hom.app M ≫ MatrixEnd.proj h a

omit [IsAlgClosed k] in
@[reassoc (attr := simp)] theorem split : embed k a p ≫ project k h a = 𝟙 H := by
  unfold embed project
  erw [Category.assoc,← whiskerLeft_comp_assoc,p.iso.inv_hom_id_app,whiskerLeft_id,
    Category.id_comp,MatrixEnd.split]

theorem balanced : relativeTensor.Balanced (R).action (N := M) (project k h a) :=
  raise_balanced k p (MatrixEnd.balanced k h a)

theorem factor {X : C} {g : (J) ⊗ M ⟶ X} (b : relativeTensor.Balanced (R).action g) :
    project k h a ≫ embed k a p ≫ g = g := by
  have t := (MatrixEnd.balanced_iff k h a _).mp (lower_balanced k p b)
  unfold project embed
  erw [Category.assoc,Category.assoc,t,← whiskerLeft_comp_assoc,
    p.iso.hom_inv_id_app,whiskerLeft_id,Category.id_comp]

def comparison : (T) ≅ H := by
  let u := relativeTensor.homEquiv (R).action (N := M) H
  let f := u.symm ⟨project k h a,balanced k h a⟩
  have w : πM ≫ f = project k h a :=
    congrArg Subtype.val (u.apply_symm_apply ⟨_,balanced k h a⟩)
  refine ⟨f,embed k a p ≫ πM,?_,by rw [Category.assoc,w,split]⟩
  let : Epi (πM) := coequalizer.π_epi
  apply (cancel_epi (πM)).mp
  rw [← Category.assoc,w,Category.comp_id]
  exact factor k h a (relativeTensor.balanced_π (R).action (N := M))

theorem comparison_π : πM ≫ (comparison k h a).hom = project k h a :=
  congrArg Subtype.val ((relativeTensor.homEquiv (R).action (N := M) H).apply_symm_apply
    ⟨project k h a,balanced k h a⟩)

def rep : ModuleInternalHom C (R) (R) (T) := a.ofIsoObj (comparison k h a)

theorem projection : project k h (rep k h a) = πM := by
  apply (cancel_mono (comparison k h a).hom).mp
  rw [comparison_π]
  unfold project
  rw [Category.assoc]
  apply congrArg
  apply a.homEquiv.injective
  change (rep k h a).homEquiv (MatrixEnd.proj h (rep k h a)) = a.homEquiv (MatrixEnd.proj h a)
  rw [MatrixEnd.proj,MatrixEnd.proj,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end CatLib.FrobeniusPairing.LeftEnd
