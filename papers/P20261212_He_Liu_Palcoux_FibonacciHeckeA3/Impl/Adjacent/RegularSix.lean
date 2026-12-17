/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Unreverse
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Restriction
public import CatLib.FusionCategory.Morita.RegularOrbit
public import CatLib.FusionCategory.Dimension.PairedEnds

/-! # The regular six-object orbit in the rank-eight dual

We can extract the desired tensor functor without a classification of
the type A₂ fusion categories. Restrict the dual action to the first
six labels. An internal end of dimension `9 + 12φ` with a two-dimensional
endomorphism space loses its only nontrivial constituent on restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.HeckeCenter.Eight
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open Frobenius.Local Actions
open scoped MonoidalLeftAction goldenRatio Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {D : Type} [Category.{0} D] [FusionCategory ℂ D] (g : Fin 8 ≃ SimpleClass D)
    (unit : g 0 = fusionUnitClass ℂ) (dims : Row.r8.Realizes g)
    (table : categoryTable ℂ g = based)
    [Fintype (SimpleClass D)]

omit [Fintype (SimpleClass D)] in
include unit table in
theorem six_subcategory :
    ∃ S : ClosedSimpleClasses ℂ D, ∀ i, S.mem (g i) ↔ i.val < 6 := by
  let P (i : SimpleClass D) := (g.symm i).val < 6
  have o : P (fusionUnitClass ℂ) := by simp [P,← unit]
  have closed (i j k : SimpleClass D) (a : P i) (b : P j)
      (p : fusionMultiplicity ℂ i.rep j.rep k.rep ≠ 0) : P k := by
    obtain ⟨x,rfl⟩ := g.surjective i
    obtain ⟨y,rfl⟩ := g.surjective j
    obtain ⟨z,rfl⟩ := g.surjective k
    simp only [P,Equiv.symm_apply_apply] at a b ⊢
    change categoryTable ℂ g x y z ≠ 0 at p
    rw [table] at p
    exact (show ∀ i j k : Fin 8, i.val < 6 → j.val < 6 → based i j k ≠ 0 → k.val < 6 by
      decide +kernel) x y z a b p
  refine ⟨ClosedSimpleClasses.ofTensorClosed ℂ P o closed,fun i => ?_⟩
  change P (g i) ↔ _
  simp [P]

private theorem small_part (a : Fin 8 → ℕ) (one : a 0 = 1)
    (total : ∑ i, a i * a i = 2)
    (dim : ∑ i : Fin 8, (a i : ℝ) * Row.r8.dim i = 9 + 12*φ) :
    ∀ i : Fin 8, i.val < 6 → a i = if i = 0 then 1 else 0 := by
  have c := GoldenRatio.coeff_nat (a := ∑ i : Fin 8, a i * Row.r8.a i)
    (b := ∑ i : Fin 8, a i * Row.r8.b i) (c := 9) (d := 12) (by
      simp only [Row.dim,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul] at dim
      push_cast
      exact dim)
  have sum := c.1
  have le : ∑ i, a i ≤ 2 := by
    rw [← total]
    exact Finset.sum_le_sum fun i _ => Nat.le_mul_self _
  simp [Fin.sum_univ_succ, Row.a] at sum le
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

include unit dims in
theorem end_support (B : D) (one : Module.finrank ℂ (𝟙_ D ⟶ B) = 1)
    (two : Module.finrank ℂ (B ⟶ B) = 2) (dim : fusionFPDim ℂ B = 9 + 12*φ) :
    ∀ i : Fin 8, i.val < 6 → Module.finrank ℂ ((g i).rep ⟶ B) =
      Module.finrank ℂ ((g i).rep ⟶ 𝟙_ D) := by
  let u : (g 0).rep ≅ 𝟙_ D := eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  let a (i : Fin 8) := Module.finrank ℂ ((g i).rep ⟶ B)
  have o : a 0 = 1 := (Linear.homCongr ℂ u (Iso.refl B)).finrank_eq.trans one
  have total := (hom_finrank_map_eq_sum_simples ℂ (𝟭 D) B B).symm.trans two
  change ∑ i : SimpleClass D, Module.finrank ℂ (i.rep ⟶ B) * Module.finrank ℂ (B ⟶ i.rep) = 2 at total
  simp_rw [← simple_hom_finrank_swap ℂ _ B] at total
  rw [← g.sum_comp] at total
  rw [fusionFPDim_sum_simples, ← g.sum_comp] at dim
  have d (i : Fin 8) : fusionFPDim ℂ (g i).rep = Row.r8.dim i := dims i
  simp_rw [d] at dim
  intro i hi
  rw [(Linear.homCongr ℂ (Iso.refl (g i).rep) u.symm).finrank_eq, simpleClass_hom_finrank,
    g.injective.eq_iff]
  have eq := small_part a o total dim i hi
  split <;> split at eq <;> first | exact eq | contradiction

variable (S : ClosedSimpleClasses ℂ D) (mem : ∀ i, S.mem (g i) ↔ i.val < 6)

omit [Fintype (SimpleClass D)] in
include g mem in
theorem six_size : Nat.card (SimpleClass S.Category) = 6 := by
  rw [Nat.card_congr S.simpleEquiv, ← Nat.card_congr (g.subtypeEquiv
    (p := fun i => i.val < 6) (fun i => (mem i).symm)), Nat.card_eq_fintype_card]
  decide

include unit dims mem in
/-- Restricting the action identifies the module category with the
regular module of the six-object subcategory. -/
theorem regular_six {M : Type} [Category.{0} M] [Abelian M] [Linear ℂ M]
    [FiniteAbelianCategory ℂ M] [MonoidalLeftAction D M] [LinearModuleCategory D M ℂ]
    (ss : ∀ m : M, IsFiniteSemisimple m) (card : Nat.card (SimpleClass M) = 6)
    (m : SimpleClass M) {B : D} (r : ModuleInternalHom D m.rep m.rep B)
    (two : Module.finrank ℂ (B ⟶ B) = 2) (dim : fusionFPDim ℂ B = 9 + 12*φ) :
    letI := RestrictAction.action S.property.ι M
    Nonempty (ModuleEquivalence S.Category M S.Category) := by
  let := RestrictAction.action S.property.ι M
  let := restriction_linear (M := M) S
  let q (y : M) := fusionWitness (C := S.Category) ℂ m.rep y
  have diag := end_support g unit dims B (internalEnd_connected r) two dim
  have small (i : SimpleClass S.Category) :
      Module.finrank ℂ (m.rep ⟶ i.rep ⊙ₗ m.rep) = Module.finrank ℂ (i.rep ⟶ 𝟙_ S.Category) := by
    let j := (S.simpleEquiv i).1
    let : (actionRight D m.rep).Additive := Functor.additive_of_preserves_binary_products _
    have val : Module.finrank ℂ (j.rep ⟶ B) = Module.finrank ℂ (j.rep ⟶ 𝟙_ D) := by
      obtain ⟨l,hl⟩ := g.surjective j
      have hj : S.mem j := (S.simpleEquiv i).2
      rw [← hl] at hj ⊢
      exact diag l ((mem l).mp hj)
    let a := S.underlyingRepIso i
    let b := LinearEquiv.ofBijective
      (S.property.ι.mapLinearMap ℂ (X := i.rep) (Y := 𝟙_ S.Category))
      ⟨S.property.ι.map_injective,S.property.ι.map_surjective⟩
    rw [(ss _).finrank_simple_swap ℂ m]
    change Module.finrank ℂ (i.rep.obj ⊙ₗ m.rep ⟶ m.rep) = _
    refine (Linear.homCongr ℂ ((actionRight D m.rep).mapIso a) (Iso.refl m.rep)).finrank_eq.symm.trans ?_
    refine (actingHomLinearEquiv ℂ r j.rep).finrank_eq.symm.trans (val.trans ?_)
    exact (Linear.homCongr ℂ a (Iso.refl (𝟙_ D))).finrank_eq.trans b.finrank_eq.symm
  obtain ⟨a⟩ := internal_end_iso (Equiv.refl _) ss m (q m.rep) (𝟙_ S.Category) small
  exact regular_of_unit_end ℂ ss m.rep q a ((six_size g S mem).trans card.symm)

end CatLib.MoritaClassification.HeckeCenter.Eight
