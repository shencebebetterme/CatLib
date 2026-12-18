/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:59:31 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CentralizerTest
public import CatLib.CategoryTheory.Abelian.SimpleComponents
public import CatLib.FusionCategory.RelativeProduct.Projection

/-! # Distinguishing simple constituents with monodromy eigenvalues -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter Limits
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] {A : Type*} {Y : C}

theorem detect_map (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {Y : C} (p : Y ⟶ Y) (hp : p ≠ 0) :
    ∃ i : SimpleClass C, ∃ f : i.rep ⟶ Y, f ≫ p ≠ 0 := by
  by_contra! h
  exact hp (hom_ext_from_simple k fun i f => by rw [h,comp_zero])

omit [IsAlgClosed k] in
theorem eigenvalue {i j : SimpleClass C} {p q : Y ⟶ Y} {z : kˣ}
    (f : i.rep ⟶ Y) (g : j.rep ⟶ Y) (nf : f ≫ p ≠ 0) (ng : g ≫ q ≠ 0)
    (e : (p ⊗ₘ q) ≫ (doubleBraiding Y Y).hom = (z : k) • (p ⊗ₘ q)) :
    (doubleBraiding i.rep j.rep).hom = (z : k) • 𝟙 _ := by
  let := mono_of_nonzero_from_simple nf
  let := mono_of_nonzero_from_simple ng
  have ret {V : C} (m : V ⟶ Y) [Mono m] : ∃ s : Y ⟶ V, m ≫ s = 𝟙 V := by
    let := FusionCategory.projective k V
    let := injective_of_projective V
    exact ⟨Injective.factorThru (𝟙 V) m,Injective.comp_factorThru (𝟙 V) m⟩
  obtain ⟨s,hs⟩ := ret (f ≫ p)
  obtain ⟨t,ht⟩ := ret (g ≫ q)
  let m := (f ≫ p) ⊗ₘ (g ≫ q)
  have r : m ≫ (s ⊗ₘ t) = 𝟙 _ := by
    unfold m
    rw [tensorHom_comp_tensorHom,hs,ht,id_tensorHom_id]
  have eq : m ≫ (doubleBraiding Y Y).hom = (z : k) • m := by
    unfold m
    rw [← tensorHom_comp_tensorHom,Category.assoc,e,Linear.comp_smul]
  have nat : (doubleBraiding i.rep j.rep).hom ≫ m = m ≫ (doubleBraiding Y Y).hom := by
    unfold m
    change ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ _ = _ ≫ (β_ _ _).hom ≫ (β_ _ _).hom
    rw [Category.assoc]
    rw [← braiding_naturality,← Category.assoc,← braiding_naturality,Category.assoc]
  calc
    _ = ((doubleBraiding i.rep j.rep).hom ≫ m) ≫ (s ⊗ₘ t) := by rw [Category.assoc,r,Category.comp_id]
    _ = _ := by rw [nat,eq,Linear.smul_comp,r]

/-- A collection of monodromy blocks with pairwise distinct rows must
occupy at least that many simple labels. -/
theorem distinguish (p : A → (Y ⟶ Y)) (nz : ∀ a, p a ≠ 0)
    (b : A → A → kˣ) (sep : ∀ i j, (∀ l, b i l = b j l) → i = j)
    (e : ∀ i j, (p i ⊗ₘ p j) ≫ (doubleBraiding Y Y).hom = (b i j : k) • (p i ⊗ₘ p j)) :
    ∃ a : A ↪ SimpleClass C, ∀ i, ∃ f : (a i).rep ⟶ Y, f ≫ p i ≠ 0 := by
  choose a f hf using fun i => detect_map k (p i) (nz i)
  have val (i j) := eigenvalue (i := a i) (j := a j) (f i) (f j) (hf i) (hf j) (e i j)
  refine ⟨⟨a,?_⟩,fun i => ⟨f i,hf i⟩⟩
  intro i j same
  apply sep
  intro l
  have q := val i l
  rw [same] at q
  have id : 𝟙 ((a j).rep ⊗ (a l).rep) ≠ 0 := by
    intro h
    have z := fusionFPDim_of_isZero k ((Limits.IsZero.iff_id_eq_zero _).mpr h)
    rw [fusionFPDim_tensor] at z
    exact (mul_pos (fusionFPDim_rep_pos k _) (fusionFPDim_rep_pos k _)).ne' z
  exact Units.ext (smul_left_injective k id (q.symm.trans (val j l)))

end CatLib.DiagonalBraid
