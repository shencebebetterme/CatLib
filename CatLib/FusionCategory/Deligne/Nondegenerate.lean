/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:41:59 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.NondegenerateImage
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Centralizers and nondegeneracy in the Deligne product

The monodromy of `X ⊠ 𝟙` with `V ⊠ W` is `M(X,V) ⊗ₜ id`. For nonzero
`W` this detects precisely whether `X` centralizes `V`. Consequently, when
`C` is nondegenerate its centralizer in `C ⊠ D` is exactly the image of `D`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
namespace CatLib.DeligneTensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]

local notation "L" => LinearTensorProduct k C D
local notation "Q" => FusionProduct k C D
local notation "F" => leftFactor k C D
local notation "J" => rightFactor k C D
local notation "T" => purePairs k C D

/-- Each simple of the matrix Deligne product is represented by a pair of simples. -/
theorem exists_simple_pair (i : SimpleClass Q) :
    ∃ (v : SimpleClass C) (w : SimpleClass D), Nonempty (i.rep ≅ (T).obj (v.rep,w.rep)) := by
  let c := labelEquiv k C
  let d := labelEquiv k D
  let sc := split_of_isAlgClosed C k
  let sd := split_of_isAlgClosed D k
  have hc := IsMultifusionCategory.semisimple (C := C) (k := k)
  have hd := IsMultifusionCategory.semisimple (C := D) (k := k)
  let e := simpleEquiv c d sc sd hc hd (ofFusion k C D)
  obtain ⟨p,rfl⟩ := e.surjective i
  exact ⟨c p.1,d p.2,⟨simpleEquivRepIso c d sc sd hc hd (ofFusion k C D) p ≪≫
    (ofFusionExteriorIso k C D).app _⟩⟩

omit [IsAlgClosed k] in
/-- Objects from distinct factors centralize each other. -/
theorem factors_centralize (X : C) (Y : D) : Centralizes ((F).obj X) ((J).obj Y) := by
  let A : L := ⟨X, 𝟙_ D⟩
  let B : L := ⟨𝟙_ C, Y⟩
  change Centralizes ((Mat_.embedding L).obj A) ((Mat_.embedding L).obj B)
  rw [centralizes_map_iff]
  change ((β_ X (𝟙_ C)).hom ≫ (β_ (𝟙_ C) X).hom) ⊗ₜ[k]
      ((β_ (𝟙_ D) Y).hom ≫ (β_ Y (𝟙_ D)).hom) = 𝟙 (X ⊗ 𝟙_ C) ⊗ₜ[k] 𝟙 ((𝟙_ D) ⊗ Y)
  exact congrArg₂ (TensorProduct.tmul k) (Centralizes.unit_left X).symm (Centralizes.unit_left Y)

omit [IsAlgClosed k] in
/-- A nonzero second component detects monodromy in the first component. -/
theorem centralizes_left_pair (X V : C) (W : D) [Simple W] :
    Centralizes ((F).obj X) ((T).obj (V,W)) ↔ Centralizes X V := by
  let A : L := ⟨X, 𝟙_ D⟩
  let B : L := ⟨V,W⟩
  change Centralizes ((Mat_.embedding L).obj A) ((Mat_.embedding L).obj B) ↔ _
  rw [centralizes_map_iff]
  change ((β_ X V).hom ≫ (β_ V X).hom) ⊗ₜ[k]
      ((β_ (𝟙_ D) W).hom ≫ (β_ W (𝟙_ D)).hom) =
      𝟙 (X ⊗ V) ⊗ₜ[k] 𝟙 ((𝟙_ D) ⊗ W) ↔ (β_ X V).hom ≫ (β_ V X).hom = 𝟙 (X ⊗ V)
  have hu : (β_ (𝟙_ D) W).hom ≫ (β_ W (𝟙_ D)).hom = 𝟙 _ := Centralizes.unit_left W
  rw [hu]
  let : Simple ((𝟙_ D) ⊗ W) := Simple.of_iso (λ_ W)
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one k (id_nonzero ((𝟙_ D) ⊗ W))
  let R := (TensorProduct.rid k (X ⊗ V ⟶ X ⊗ V)).toLinearMap.comp (φ.lTensor _)
  exact ⟨fun h => by simpa [R,e] using congrArg R h, fun h => by rw [h]⟩

/-- For nondegenerate `C`, the full centralizer of `C ⊠ 𝟙` is `𝟙 ⊠ D`. -/
theorem right_essImage_iff (nd : IsMugerNondegenerate C) (W : Q) :
    (J).essImage W ↔ ∀ X, Centralizes ((F).obj X) W := by
  constructor
  · rintro ⟨Y,⟨e⟩⟩ X
    exact (factors_centralize k C D X Y).of_mono_right e.inv
  · intro h
    apply (FusionImage.property k (J) (rightFullyFaithful k C D) W).mp
    rintro i ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    obtain ⟨v,w,⟨e⟩⟩ := exists_simple_pair k C D i
    have hv : v = fusionUnitClass k := by
      apply (isMugerNondegenerate_iff k).mp nd
      intro x
      let Z := (F).obj x.rep
      let := (tensorLeftAdjunction Z Zᘁ).isRightAdjoint
      have : Mono ((F).obj x.rep ◁ (e.inv ≫ f)) := (tensorLeft _).map_mono _
      exact ((centralizes_left_pair k C D x.rep v.rep w.rep).mp
        ((h x.rep).of_mono_right (e.inv ≫ f))).symm
    have t : v.rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep hv) ≪≫ fusionUnitClassRepIso k
    exact ⟨w.rep,⟨(T).mapIso (t.symm.prod (Iso.refl _)) ≪≫ e.symm⟩⟩

/-- Nondegenerate factors give a nondegenerate Deligne product. -/
theorem fusionProduct_nondegenerate (nd : IsMugerNondegenerate C) (nd' : IsMugerNondegenerate D) :
    IsMugerNondegenerate Q := by
  let := (rightFullyFaithful k C D).faithful
  let := BraidedFusionCategory.ofExisting k Q
  funext W
  apply propext
  constructor
  · intro tr
    obtain ⟨Y,⟨e⟩⟩ := (right_essImage_iff k C D nd W).mpr (fun X => (tr _ trivial).symm)
    have ht : braidedCentralizer (⊤ : ObjectProperty D) Y := fun V _ =>
      (centralizes_map_iff (J) Y V).mp (((tr _ trivial).symm.of_mono_right e.hom).symm)
    obtain ⟨n,⟨i⟩⟩ := (isSumOfTensorUnits_map_iff (J) (rightFullyFaithful k C D) Y).mpr
      ((congrFun nd' Y).mp ht)
    exact ⟨n,⟨e.symm ≪≫ i⟩⟩
  · rintro ⟨n,⟨e⟩⟩ Y _
    exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ Q)
      (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm

/-- If the first factor is nondegenerate, the second is nondegenerate
exactly when the product is. The reverse implication uses the known
description of the right factor as the centralizer of the left. -/
theorem fusionProduct_nondegenerate_iff [CharZero k] (nd : IsMugerNondegenerate C) :
    IsMugerNondegenerate Q ↔ IsMugerNondegenerate D := by
  let := BraidedFusionCategory.ofExisting k Q
  let := SimpleClass.fintype k Q
  exact ⟨fun h => FusionImage.nondegenerate_complement k (F) (leftFullyFaithful k C D)
    (J) (rightFullyFaithful k C D) nd h (right_essImage_iff k C D nd),
      fusionProduct_nondegenerate k C D nd⟩

end CatLib.DeligneTensorProduct
