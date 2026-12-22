/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:13:52 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Translation.Fixed

/-! # Full faithfulness of left translation on the exceptional sector -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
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

variable {S : ClosedSimpleClasses ℂ C} (mem : ∀ i : SimpleClass C, S.mem i ↔ i ≠ ρ)
include mem

theorem factors (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) {X : C} (hx : S.property X)
    (f : X ⊗ ρ.rep ⟶ ρ.rep) (hf : Intertwines ρ f) :
    ∃ g : X ⟶ 𝟙_ C, f = g ▷ ρ.rep ≫ (λ_ ρ.rep).hom := by
  have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
  have part (j : I) (a : j.rep ⟶ X) :
      ∃ g : j.rep ⟶ 𝟙_ C, a ▷ ρ.rep ≫ f = g ▷ ρ.rep ≫ (λ_ ρ.rep).hom := by
    by_cases e : j = u
    · subst j
      let w := (fusionUnitClassRepIso (C:=C) ℂ) ▷ᵢ ρ.rep ≪≫ λ_ ρ.rep
      obtain ⟨c,t⟩ := (split_of_isAlgClosed C ℂ ρ.rep).surjective (End.of (w.inv ≫ a ▷ ρ.rep ≫ f))
      have eq : c • 𝟙 ρ.rep = w.inv ≫ a ▷ ρ.rep ≫ f := by
        simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom t
      refine ⟨c • (fusionUnitClassRepIso ℂ).hom,?_⟩
      rw [MonoidalLinear.smul_whiskerRight,Linear.smul_comp]
      change _ = c • w.hom
      rw [← Category.comp_id w.hom,← Linear.comp_smul,eq,Iso.hom_inv_id_assoc]
    refine ⟨0,?_⟩
    by_cases na : a = 0
    · simp [na]
    rw [MonoidalPreadditive.zero_whiskerRight,zero_comp]
    apply h.intertwiner_zero irr j ((mem j).mp (hx j ⟨a,na⟩)) e
    intro i hi b
    rw [whisker_exchange_assoc a b,hf i hi]
    monoidal
  obtain ⟨n',v,⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let B := fun j => (v j).rep
  let π := fun j => e.hom ≫ biproduct.π B j
  let ι := fun j => biproduct.ι B j ≫ e.inv
  have total : ∑ j, π j ≫ ι j = 𝟙 X := by
    simp only [π,ι,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  choose g hg using fun j => part (v j) (ι j)
  refine ⟨∑ j, π j ≫ g j,?_⟩
  calc
    _ = (∑ j, π j ≫ ι j) ▷ ρ.rep ≫ f := by rw [total,id_whiskerRight,Category.id_comp]
    _ = _ := by simp only [sum_whiskerRight,comp_whiskerRight,Preadditive.sum_comp,Category.assoc,hg]

omit mem in
/-- The matrix of a module transformation at the single simple object must
commute with all splittings of its right translates. -/
def Compatible (ρ : SimpleClass C) {X Y : C} (f : X ⊗ ρ.rep ⟶ Y ⊗ ρ.rep) : Prop :=
  ∀ i : I, i ≠ ρ → ∀ a : ρ.rep ⊗ i.rep ⟶ ρ.rep, X ◁ a ≫ f =
    (α_ X ρ.rep i.rep).inv ≫ f ▷ i.rep ≫ (α_ Y ρ.rep i.rep).hom ≫ Y ◁ a

omit mem [Fintype (SimpleClass C)] in
theorem Compatible.mate {X Y : C} {f : X ⊗ ρ.rep ⟶ Y ⊗ ρ.rep} (hf : Compatible ρ f) :
    Intertwines ρ ((α_ (Yᘁ : C) X ρ.rep).hom ≫
      (tensorLeftHomEquiv _ Y (Yᘁ : C) _).symm f) := by
  intro i hi a
  let B := (Yᘁ : C)
  let v := ε_ Y (Yᘁ : C)
  dsimp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ B ◁ (X ◁ a ≫ f) ⊗≫ v ▷ ρ.rep ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_comp]
      unfold B v
      monoidal
    _ = 𝟙 _ ⊗≫ (B ◁ f) ▷ i.rep ⊗≫ ((B ⊗ Y) ◁ a ≫ v ▷ ρ.rep) ⊗≫ 𝟙 _ := by
      rw [hf i hi a]
      monoidal
    _ = _ := by rw [whisker_exchange]; unfold B v; monoidal

theorem translation_full (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {X Y : C} (hx : S.property X) (hy : S.property Y) (f : X ⊗ ρ.rep ⟶ Y ⊗ ρ.rep)
    (hf : Compatible ρ f) : ∃ g : X ⟶ Y, f = g ▷ ρ.rep := by
  obtain ⟨g,hg⟩ := factors mem irr (S.isTensor.tensor (S.rightDual_mem hy) hx) _ hf.mate
  let a := tensorLeftHomEquiv X Y (Yᘁ : C) (𝟙_ C) g ≫ (ρ_ Y).hom
  refine ⟨a,?_⟩
  let E := tensorLeftHomEquiv (X ⊗ ρ.rep) Y (Yᘁ : C) ρ.rep
  have eq : E.symm f = (α_ _ _ _).inv ≫ g ▷ ρ.rep ≫ (λ_ _).hom :=
    (Iso.eq_inv_comp _).mpr hg
  rw [← E.apply_symm_apply f,eq]
  dsimp only [a,E,tensorLeftHomEquiv,Equiv.coe_fn_mk]
  monoidal

omit mem [Fintype (SimpleClass C)] in
theorem Compatible.of_hom {X Y : C} (f : X ⟶ Y) : Compatible ρ (f ▷ ρ.rep) := by
  intro i _ a
  rw [whisker_exchange]
  monoidal

omit mem [Fintype (SimpleClass C)] in
theorem faithful_translation (ρ : I) : (tensorRight ρ.rep).Faithful := by
  let (Y : C) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) Y
  obtain ⟨_,_⟩ := exact_of_all_projective (tensorRight ρ.rep)
  apply faithful_of_detects_zero
  intro Y z
  by_contra nz
  have e : fusionFPDim ℂ (Y ⊗ ρ.rep) = 0 := fusionFPDim_of_isZero ℂ z
  rw [fusionFPDim_tensor] at e
  exact (mul_pos (fusionFPDim_pos_of_nonzero ℂ Y nz) (fusionFPDim_rep_pos ℂ ρ)).ne' e

/-- A map between left translates is compatible with the ordinary right action
exactly when it comes from a unique map between the translating objects. -/
theorem translation_iff (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {X Y : C} (hx : S.property X) (hy : S.property Y) (f : X ⊗ ρ.rep ⟶ Y ⊗ ρ.rep) :
    Compatible ρ f ↔ ∃! g : X ⟶ Y, f = g ▷ ρ.rep := by
  constructor
  · intro hf
    obtain ⟨g,e⟩ := translation_full mem irr hx hy f hf
    let := faithful_translation ρ
    exact ⟨g,e,fun a ha => (tensorRight ρ.rep).map_injective (ha.symm.trans e)⟩
  rintro ⟨g,rfl,_⟩
  exact Compatible.of_hom g

end CatLib.IsNearIntegralAt
