/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:10:57 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.InductionCut

/-! # Closing a right module intertwiner around an ordinary strand -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option synthInstance.maxHeartbeats 16000
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 160
open InducedUnit CharacterProjector
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)


local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "u" => fusionUnitClass (C:=C) ℂ


open scoped MonoidalCategory

/-- Intertwiners for the right action of the complement on the one-simple sector. -/
def Intertwines (ρ : SimpleClass C) {X : C} (f : X ⊗ ρ.rep ⟶ ρ.rep) : Prop :=
  ∀ i : I, i ≠ ρ → ∀ a : ρ.rep ⊗ i.rep ⟶ ρ.rep,
    X ◁ a ≫ f = (α_ X ρ.rep i.rep).inv ≫ f ▷ i.rep ≫ a

def curryAt (ρ : SimpleClass C) {X : C} (f : X ⊗ ρ.rep ⟶ ρ.rep) : X ⟶ (W) ρ :=
  tensorRightHomEquiv _ ρ.rep (ρ.repᘁ : C) _ (f ≫ (ρ_ _).inv)

omit [Fintype (SimpleClass C)] in
theorem curryAt_zero {X : C} {f : X ⊗ ρ.rep ⟶ ρ.rep} (z : curryAt ρ f = 0) : f = 0 := by
  let E := tensorRightHomLinearEquiv ℂ X ρ.rep (ρ.repᘁ : C) (ρ.rep ⊗ 𝟙_ C)
  have v := E.injective (z.trans E.map_zero.symm)
  simpa using congrArg (fun g => g ≫ (ρ_ ρ.rep).hom) v

include h in
theorem intertwines_family {X : C} {f : X ⊗ ρ.rep ⟶ ρ.rep} (hf : Intertwines ρ f)
    (i : I) (hi : i ≠ ρ) :
    (inductionEndEquiv ℂ X (𝟙_ C) (curryAt ρ f ≫ biproduct.ι (W) ρ)).app (ρ.rep ⊗ i.rep) =
      (α_ X ρ.rep i.rep).inv ≫ f ▷ i.rep ≫ (ρ_ _).inv := by
  let F := inductionEndEquiv ℂ X (𝟙_ C) (curryAt ρ f ≫ biproduct.ι (W) ρ)
  have z : F.app ρ.rep = f ≫ (ρ_ _).inv := by
    unfold F
    rw [inductionEndEquiv_app_rep,Category.assoc,biproduct.ι_π_self,Category.comp_id,
      curryAt,Equiv.symm_apply_apply]
  obtain ⟨n',v,⟨e⟩⟩ := exists_rep_decomposition ℂ (ρ.rep ⊗ i.rep)
  let B := fun j => (v j).rep
  let π := fun j => e.hom ≫ biproduct.π B j
  let ι := fun j => biproduct.ι B j ≫ e.inv
  have total : ∑ j, π j ≫ ι j = 𝟙 _ := by
    simp only [π,ι,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  have one (l : I) (a : ρ.rep ⊗ i.rep ⟶ l.rep) :
      X ◁ a ≫ F.app l.rep = (α_ X ρ.rep i.rep).inv ≫ f ▷ i.rep ≫ a ≫ (ρ_ _).inv := by
    by_cases hl : l = ρ
    · subst l
      rw [z,← Category.assoc,hf i hi a,Category.assoc,Category.assoc]
    have no : a = 0 := by
      by_contra na
      have nz : fusionMultiplicity ℂ ρ.rep i.rep l.rep ≠ 0 := by
        rw [fusionMultiplicity,simple_hom_finrank_swap]
        exact Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨a,na⟩)
      exact hl (((h.product_grade ρ i l nz).2 hi).mpr rfl)
    simp [no]
  rw [endFamily_sum ℂ _ e]
  change (∑ j, X ◁ π j ≫ F.app (v j).rep ≫ ι j ▷ (𝟙_ C)) = _
  simp_rw [← Category.assoc,one,Category.assoc,← rightUnitor_inv_naturality,
    ← Category.assoc (π _),← Preadditive.comp_sum,← Preadditive.sum_comp,total,Category.id_comp]

omit [Fintype (SimpleClass C)] in
theorem wrapAt_whisker {X A : C} (f : X ⊗ A ⟶ A) (B : C) :
    wrapAt p A B ((α_ X A B).inv ≫ f ▷ B ≫ (ρ_ _).inv) =
      pivotalDimension ℂ p B • (f ≫ (ρ_ _).inv) := by
  have circle : η_ B (Bᘁ) ≫ pivotalCap p B = pivotalDimension ℂ p B • 𝟙 _ :=
    quantumDimension_asHom ℂ (p.iso.hom.app B)
  unfold wrapAt
  calc
    _ = 𝟙 (X ⊗ A) ⊗≫ ((X ⊗ A) ◁ η_ B (Bᘁ) ≫ f ▷ (B ⊗ (Bᘁ : C))) ⊗≫
        A ◁ pivotalCap p B ⊗≫ 𝟙 (A ⊗ 𝟙_ C) := by monoidal
    _ = f ≫ (ρ_ _).inv ≫ A ◁ (η_ B (Bᘁ) ≫ pivotalCap p B) := by
      rw [whisker_exchange,whiskerLeft_comp]
      monoidal
    _ = _ := by rw [circle]; simp [Linear.comp_smul]

include h in
theorem intertwines_transfer {X : C} {f : X ⊗ ρ.rep ⟶ ρ.rep} (hf : Intertwines ρ f)
    (i : I) (hi : i ≠ ρ) :
    curryAt ρ f ≫ biproduct.ι (W) ρ ≫ (transferEnd ℂ p i.rep).f ≫ biproduct.π (W) ρ =
      pivotalDimension ℂ p i.rep • curryAt ρ f := by
  let E := tensorRightHomLinearEquiv ℂ X ρ.rep (ρ.repᘁ : C) (ρ.rep ⊗ 𝟙_ C)
  have e := transfer_family ℂ p ρ.rep i.rep (curryAt ρ f ≫ biproduct.ι (W) ρ)
  rw [inductionEndEquiv_app_rep,h.intertwines_family hf i hi,wrapAt_whisker] at e
  simp only [Category.assoc] at e
  apply E.symm.injective
  rw [map_smul,show E.symm (curryAt ρ f) = _ from E.symm_apply_apply (f ≫ (ρ_ _).inv)]
  exact e

end CatLib.IsNearIntegralAt
