/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:10:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndUnitPart

/-! # Ordinary representatives on the trivial summand

After projecting the final slot, every finite point is a finite sum of
points with a separate invariant factor in that slot.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory Limits
open scoped IndTensor TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)
local notation "u" => fusionUnitClass (C := C) ℂ

theorem selected_induction {X Y : Ind C} {A : C} (z : (J).obj A ⟶ X ⊗ Y)
    (P : ((J).obj A ⟶ X ⊗ Y) → Prop) (zero : P 0)
    (add : ∀ v w, P v → P w → P (v + w))
    (sep : ∀ (v : (J).obj A ⟶ X) (b : 𝟙_ (Ind C) ⟶ Y),
      P (v ≫ (ρ_ X).inv ≫ X ◁ b)) :
    P (z ≫ X ◁ unitPart Y) := by
  obtain ⟨U,V,x,y,w,rfl⟩ := IndTensor.exists_pair (X := X) (Y := Y) z
  let v := (J).map w ≫ IndTensor.pair x (𝟙 ((J).obj V))
  have eq : (J).map w ≫ IndTensor.pair x y = v ≫ X ◁ y := by
    change _ = (_ ≫ _) ≫ IndTensor.push (𝟙 X) y
    rw [Category.assoc, IndTensor.pair_push, Category.comp_id, Category.id_comp]
  rw [eq, Category.assoc, ← whiskerLeft_comp]
  obtain ⟨n, a, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) V).exists_rep_decomposition
  let W := fun j => (a j).rep
  let r := fun j => e.hom ≫ biproduct.π W j
  let t := fun j => biproduct.ι W j ≫ e.inv
  have he : ∑ j, (J).map (r j) ≫ (J).map (t j) ≫ y = y := by
    simp only [r, t, ← Functor.map_comp_assoc, Category.assoc, ← Preadditive.sum_comp,
      ← Functor.map_sum, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [biproduct.total, Category.comp_id, Iso.hom_inv_id, (J).map_id, Category.id_comp]
  rw [← he, Preadditive.sum_comp, whiskerLeft_sum, Preadditive.comp_sum]
  refine Finset.sum_induction _ _ add zero ?_
  intro j _
  rw [Category.assoc ((J).map (r j)), unitPart_simple (a j)]
  split
  · next hi =>
    let i : (J).obj (a j).rep ≅ 𝟙_ (Ind C) :=
      (J).mapIso (eqToIso (congrArg SimpleClass.rep hi) ≪≫ fusionUnitClassRepIso ℂ)
    have h := sep (v ≫ X ◁ ((J).map (r j) ≫ i.hom) ≫ (ρ_ X).hom)
      (i.inv ≫ (J).map (t j) ≫ y)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp] at h
    exact h
  · simpa using zero

theorem selected_pair (X Y : Ind C) (z : 𝟙_ (Ind C) ⟶ X ⊗ Y) :
    z ≫ X ◁ unitPart Y ∈ LinearMap.range (pairLinear ℂ X Y) := by
  refine selected_induction (A := 𝟙_ C) z (fun w => w ∈ LinearMap.range (pairLinear ℂ X Y))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) ?_
  intro a b
  refine ⟨a ⊗ₜ[ℂ] b, ?_⟩
  rw [pairLinear_tmul, pair, tensorHom_def, unitors_inv_equal,
    ← rightUnitor_inv_naturality_assoc]

theorem selected_extend {X B : Ind C} {M : Type} [AddCommGroup M] [Module ℂ M]
    (q : X ⟶ X) (c : M →ₗ[ℂ] (𝟙_ (Ind C) ⟶ X))
    (hc : ∀ z, z ≫ q ∈ LinearMap.range c) (z : 𝟙_ (Ind C) ⟶ X ⊗ B) :
    z ≫ (q ⊗ₘ unitPart B) ∈ LinearMap.range ((pairLinear ℂ X B).comp
      (TensorProduct.map c LinearMap.id)) := by
  rw [tensorHom_def', ← Category.assoc]
  obtain ⟨t, ht⟩ := selected_pair X B z
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨x,hx⟩ := hc a
    exact ⟨x ⊗ₜ[ℂ] b, by rw [LinearMap.comp_apply, TensorProduct.map_tmul, hx, LinearMap.id_apply,
      pairLinear_tmul, pairLinear_tmul, pair_left]⟩
  | add a b ha hb =>
    rw [map_add, Preadditive.add_comp]
    exact Submodule.add_mem _ ha hb

end CatLib.Frobenius.Hochschild
