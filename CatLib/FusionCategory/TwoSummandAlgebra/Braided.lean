/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:12:09 +08:00
-/
module

public import CatLib.FusionCategory.TwoSummandAlgebra.Separable
public import CatLib.TensorCategory.Braided.ThreeStrands

/-! # Braided algebras with one nontrivial summand

In the multiplicity-one case the scalar component of associativity
follows automatically from the braiding. The vector component is the
half-twist invariance of a three-input operation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoSummandAlgebra
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj ThreeStrands
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
attribute [local instance] Abelian.hasFiniteBiproducts
variable {J : C} (q : J ⊗ J ⟶ 𝟙_ C) (p : J ⊗ J ⟶ J)
  (bq : (β_ J J).hom ≫ q = q) (bp : (β_ J J).hom ≫ p = p)

include bq bp

theorem scalar (n : p ▷ J ≫ q ≠ 0) (d : Module.finrank ℂ (triple J ⟶ 𝟙_ C) = 1) :
    p ▷ J ≫ q = (α_ J J J).hom ≫ J ◁ p ≫ q := by
  let v := p ▷ J ≫ q
  have f : (first J).hom ≫ v = v := by
    change (β_ J J).hom ▷ J ≫ p ▷ J ≫ q = _
    rw [←comp_whiskerRight_assoc,bp]
  obtain ⟨z,h⟩ := (finrank_eq_one_iff_of_nonzero' v n).mp d ((turn J).hom ≫ v)
  have t : (turn J).hom ≫ (turn J).hom ≫ v = (turn J).hom ≫ v := by
    rw [←Category.assoc,turn_sq,Category.assoc]
    change (first J).hom ≫ ((turn J).hom ≫ (first J).hom) ≫ v = _
    rw [Category.assoc (turn J).hom,f,←h,Linear.comp_smul,f]
  have e := (cancel_epi (turn J).hom).mp t
  change ((α_ J J J).hom ≫ (β_ J (J ⊗ J)).hom) ≫ p ▷ J ≫ q = _ at e
  rw [Category.assoc,←braiding_naturality_right_assoc,bq] at e
  exact e.symm

theorem vector (h : act J (half J) (q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p) =
    q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p) :
    q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p =
      (α_ J J J).hom ≫ (J ◁ q ≫ (ρ_ J).hom + J ◁ p ≫ p) := by
  have e {Y : C} (f : J ⊗ J ⟶ Y) (g : Y ⊗ J ⟶ J) (u : (β_ J J).hom ≫ f = f) :
      act J (half J) (f ▷ J ≫ g) =
      (α_ J J J).hom ≫ J ◁ f ≫ (β_ J Y).hom ≫ g := by
    rw [act_apply]
    change (((α_ J J J).hom ≫ (β_ J (J ⊗ J)).hom) ≫ (β_ J J).hom ▷ J) ≫ _ = _
    rw [Category.assoc,Category.assoc,←comp_whiskerRight_assoc,u,←braiding_naturality_right_assoc]
  rw [map_add,e _ _ bq,e _ _ bp,bp,braiding_tensorUnit_right,Category.assoc,
    Iso.inv_hom_id,Category.comp_id,←Preadditive.comp_add] at h
  exact h.symm

theorem commutative :
    (β_ ((𝟙_ C) ⊞ J) ((𝟙_ C) ⊞ J)).hom ≫ product (square q p) = product (square q p) := by
  apply ext_two (𝟭 C)
  all_goals
    simp only [Functor.id_map,braiding_naturality_assoc,product_00,product_01,
      product_10,product_11,braiding_tensorUnit_left,braiding_tensorUnit_right]
    simp [←unitors_equal,square,Preadditive.comp_add,←Category.assoc,bp,bq]
  all_goals simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem connectedEtale [Simple J] (distinct : ¬ Nonempty (J ≅ (𝟙_ C))) (nz : q ≠ 0)
    (s : p ▷ J ≫ q = (α_ J J J).hom ≫ J ◁ p ≫ q)
    (v : q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p =
      (α_ J J J).hom ≫ (J ◁ q ≫ (ρ_ J).hom + J ◁ p ≫ p)) :
    letI := algebra q p s v
    IsConnectedEtaleAlgebraObject ℂ ((𝟙_ C) ⊞ J) := by
  let _ := algebra q p s v
  let _ := simple_regular distinct q p nz s v
  exact ⟨⟨⟨commutative q p bq bp⟩,separable distinct q p nz s v⟩,
    Frobenius.connected_of_simple_regular ℂ _⟩

end CatLib.TwoSummandAlgebra
