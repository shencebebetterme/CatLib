/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:18:11 +08:00
-/
module

public import CatLib.FusionCategory.Braid.PointedLabels
public import CatLib.FusionCategory.SubcategoryProjector

/-! # Isotypic projections for monodromy labels -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid.Labels
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k A C : Type*} [Field k] [IsAlgClosed k] [CommGroup A]
    [Category* C] [BraidedFusionCategory k C]

open BraidedCategory FusionCenter
variable (L : Labels k C A) (Y : C)

def p (i : A) : Y ⟶ Y := (simpleSupportProjector k (· = L.e i)).app Y

theorem comp_p (i j : A) (f : (L.e i).rep ⟶ Y) :
    f ≫ L.p Y j = if i = j then f else 0 := by
  simp only [p,comp_simpleSupportProjector,L.e.injective.eq_iff]

theorem nz (i : A) (h : ∃ f : (L.e i).rep ⟶ Y, f ≠ 0) : L.p Y i ≠ 0 := by
  obtain ⟨f,hf⟩ := h
  intro z
  have e := L.comp_p Y i i f
  rw [z,Limits.comp_zero,ite_eq_left rfl] at e
  exact hf e.symm

theorem idem (i : A) : L.p Y i ≫ L.p Y i = L.p Y i :=
  NatTrans.congr_app (simpleSupportProjector_idempotent (k := k) (· = L.e i)) Y

theorem orth (i j : A) (h : i ≠ j) : L.p Y i ≫ L.p Y j = 0 := by
  apply hom_ext_from_simple k
  intro l f
  obtain ⟨x,rfl⟩ := L.e.surjective l
  rw [← Category.assoc,comp_p,Limits.comp_zero]
  split
  · subst x
    rw [comp_p,ite_eq_right h.symm]
  · rfl

theorem value (i j : A) : Value (L.b i j) (L.p Y i) (L.p Y j) := by
  unfold Value
  apply Semisimple.map_ext_simple (tensorRight Y)
    (IsMultifusionCategory.semisimple (k := k) Y)
  intro l f
  obtain ⟨x,rfl⟩ := L.e.surjective l
  apply Semisimple.map_ext_simple (tensorLeft (L.e x).rep)
    (IsMultifusionCategory.semisimple (k := k) Y)
  intro m g
  obtain ⟨y,rfl⟩ := L.e.surjective m
  change _ ◁ g ≫ f ▷ Y ≫ _ = _ ◁ g ≫ f ▷ Y ≫ _
  rw [← Category.assoc,← Category.assoc _ (f ▷ Y),← tensorHom_def',
    Linear.comp_smul,← Category.assoc,tensorHom_comp_tensorHom,comp_p,comp_p]
  by_cases a : x = i
  · subst x
    by_cases d : y = j
    · subst y
      rw [ite_eq_left rfl,ite_eq_left rfl]
      change _ ≫ (β_ Y Y).hom ≫ (β_ Y Y).hom = _
      rw [← Category.assoc,braiding_naturality,Category.assoc,braiding_naturality,
        ← Category.assoc,show (β_ _ _).hom ≫ (β_ _ _).hom = _ from L.spec i j,
        Linear.smul_comp,Category.id_comp]
    · simp [d]
  · simp [a]

end CatLib.DiagonalBraid.Labels
