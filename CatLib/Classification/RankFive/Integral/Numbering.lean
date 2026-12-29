/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:58:48 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Tensor
public import CatLib.FusionCategory.Finiteness.IntegralRank
public import CatLib.FusionCategory.Dimension.TwoPrimeSimples
public import CatLib.FusionCategory.Dimension.RegularMatrix
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Fin

/-! # An ordered numbering of an integral fusion category with commutative fusion ring -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Data retained by the arithmetic search. -/
structure Labelled (p : Profile) (u : Flip) (x : Cube)
    (condition : Prop := p ∈ candidates) : Prop where
  profile : condition
  flip : u ∈ flips
  dual : ∀ i, p.dims (u.atLabel i) = p.dims i
  entries : x ∈ solve p u
  laws : (x.rule u).Laws 0 u.atLabel

theorem Labelled.withProfile {p : Profile} {u : Flip} {x : Cube} {A B : Prop}
    (h : Labelled p u x A) (b : B) : Labelled p u x B :=
  ⟨b,h.flip,h.dual,h.entries,h.laws⟩

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

private theorem ordered (rank : Nat.card (SimpleClass C) = 5) (d : SimpleClass C → ℕ) :
    ∃ e : Fin 5 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧
      d (e 1) ≤ d (e 2) ∧ d (e 2) ≤ d (e 3) ∧ d (e 3) ≤ d (e 4) := by
  let := SimpleClass.fintype ℂ C
  let f := (Fintype.equivFinOfCardEq (show Fintype.card (SimpleClass C) = 5 by
    rwa [← Nat.card_eq_fintype_card])).symm
  let e := (Equiv.swap 0 (f.symm (fusionUnitClass ℂ))).trans f
  let y (i : Fin 4) := d (e i.succ)
  let g := Equiv.Perm.decomposeFin.symm (0, Tuple.sort y)
  have mon : Monotone (fun i : Fin 4 => d (e (g i.succ))) := by
    simpa only [g,Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self,
      Equiv.refl_apply,Function.comp_def] using (Tuple.monotone_sort y)
  exact ⟨g.trans e,by simp [g,e,Equiv.Perm.decomposeFin_symm_apply_zero],
    mon (show (0 : Fin 4) ≤ 1 by decide), mon (show (1 : Fin 4) ≤ 2 by decide),
    mon (show (2 : Fin 4) ≤ 3 by decide)⟩

/-- Order the nonunit labels by FP dimension. No pivotal assumptions are made. -/
theorem exists_ordered (rank : Nat.card (SimpleClass C) = 5)
    (comm : ∀ i j k : SimpleClass C,
      fusionMultiplicity ℂ i.rep j.rep k.rep = fusionMultiplicity ℂ j.rep i.rep k.rep)
    (int : IsIntegralFusion (C := C) ℂ) :
    ∃ (p : Profile) (u : Flip) (x : Cube) (e : Fin 5 ≃ SimpleClass C),
      Labelled p u x (0 < p.a ∧ p.a ≤ p.b ∧ p.b ≤ p.c ∧ p.c ≤ p.d ∧ p.total ∈ candidateTotals) ∧
      e 0 = fusionUnitClass ℂ ∧ categoryTable ℂ e = x.rule u ∧
      (∀ i, fusionFPDim ℂ (e i).rep = p.dims i) ∧ fusionGlobalFPDim (C := C) ℂ = p.total := by
  let := SimpleClass.fintype ℂ C
  choose d pos df using int.exists_pos_nat
  obtain ⟨e,unit,ab,bc,cd⟩ := ordered rank d
  let p : Profile := ⟨d (e 1),d (e 2),d (e 3),d (e 4)⟩
  have dim (i : Fin 5) : fusionFPDim ℂ (e i).rep = p.dims i := by
    fin_cases i
    · change fusionFPDim ℂ (e 0).rep = ((1 : ℕ) : ℝ)
      rw [unit, fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ), fusionFPDim_unit, Nat.cast_one]
    all_goals exact df _
  have total : fusionGlobalFPDim (C := C) ℂ = p.total := by
    rw [fusionGlobalFPDim_numbering ℂ e]
    simp [dim,Profile.total,Profile.dims,Fin.sum_univ_succ,← add_assoc]
  have possible : p.total ∈ candidateTotals := by
    obtain ⟨n,f,hn,sm,hu,good⟩ := FusionCenter.Restriction.exists_class_equation total
    exact possible_total f (hn.trans_eq rank) sm hu good
  let v := fun i => e.symm (fusionDualClass ℂ (e i))
  let u : Flip := ⟨v 1,v 2,v 3,v 4⟩
  have back : v = u.atLabel := by
    funext i
    fin_cases i
    · change e.symm (fusionDualClass ℂ (e 0)) = 0
      rw [unit,fusionDualClass_unit,← unit,e.symm_apply_apply]
    all_goals rfl
  have laws : (categoryTable ℂ e).Laws 0 u.atLabel := by
    rw [← back,← e.symm_apply_apply 0,unit]
    exact categoryTable_laws ℂ e
  have dual (i : Fin 5) : p.dims (u.atLabel i) = p.dims i := by
    apply Nat.cast_injective (R := ℝ)
    rw [← dim,← dim,← back]
    unfold v
    rw [e.apply_symm_apply,fusionFPDim_iso ℂ (fusionDualClassRepIso ℂ _),fusionFPDim_dual_rep]
  have mul (i j : Fin 5) : p.dims i * p.dims j = ∑ k, categoryTable ℂ e i j k * p.dims k := by
    have h := fpDim_mul_simple ℂ (e i) (e j)
    rw [← e.sum_comp] at h
    change ∑ k, (categoryTable ℂ e i j k : ℝ) * fusionFPDim ℂ (e k).rep =
      fusionFPDim ℂ (e i).rep * fusionFPDim ℂ (e j).rep at h
    simp only [dim] at h
    exact_mod_cast h.symm
  have comm (i j k : Fin 5) : categoryTable ℂ e i j k = categoryTable ℂ e j i k :=
    comm (e i) (e j) (e k)
  have eq := rule_read laws comm
  exact ⟨p,u,Cube.read u (categoryTable ℂ e),e,
    ⟨⟨pos _,ab,bc,cd,possible⟩,mem_flips u laws.dual_involutive,dual,
      mem_solve (pos _) (pos _) (pos _) (pos _) (fits_read laws comm p dual mul),eq.symm ▸ laws⟩,
    unit,eq.symm,dim,total⟩

end

/-- A braiding supplies the additional divisibility hypotheses for the shorter sieve. -/
theorem exists_labelled {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (rank : Nat.card (SimpleClass C) = 5) (int : IsIntegralFusion (C := C) ℂ) :
    ∃ (p : Profile) (u : Flip) (x : Cube) (e : Fin 5 ≃ SimpleClass C),
      Labelled p u x ∧ e 0 = fusionUnitClass ℂ ∧ categoryTable ℂ e = x.rule u ∧
      (∀ i, fusionFPDim ℂ (e i).rep = p.dims i) ∧ fusionGlobalFPDim (C := C) ℂ = p.total := by
  have comm (i j k : SimpleClass C) :
      fusionMultiplicity ℂ i.rep j.rep k.rep = fusionMultiplicity ℂ j.rep i.rep k.rep :=
    (Linear.homCongr ℂ (Iso.refl k.rep) (β_ i.rep j.rep)).finrank_eq
  obtain ⟨p,u,x,e,h,unit,tab,dim,total⟩ := exists_ordered rank comm int
  obtain ⟨ha,ab,bc,cd,mem⟩ := h.profile
  have dvd (i : Fin 5) : p.dims i ∣ p.total := int.simple_dimension_dvd total _ (dim i)
  exact ⟨p,u,x,e,h.withProfile (possible_profile ha ab bc cd mem
    (dvd 1) (dvd 2) (dvd 3) (dvd 4)),unit,tab,dim,total⟩

end CatLib.RankFive.Integral
