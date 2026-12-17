/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:15:52 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.Rules

public import CatLib.Classification.RankFour.CubicUnitSigns
public import CatLib.Classification.RankFour.CubicDimensionRows

/-! # The eight cubic and rational constituents of the induced unit -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization CharacterProjector Matrix Parameters
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

theorem Parameters.CubicFrame.row_character {P : Parameters} {d : Fin 4→ℂ}
    (F : Parameters.CubicFrame P d) (ch : P.IsCharacter d) (i : Fin 4) :
    P.IsCharacter (cubicCharacterMatrix F.r F.τ d i) := by
  cases i using Fin.cases with
  | zero =>
    change P.IsCharacter (fun j => (F.r j:ℂ))
    constructor
    · change (F.r 0:ℂ)=1
      exact_mod_cast F.rational.1
    · intro a b
      change (F.r a:ℂ)*F.r b=∑ k,(P.tensor a b k:ℂ)*F.r k
      exact_mod_cast F.rational.2 a b
  | succ i =>
    change P.IsCharacter (fun j => F.τ i (d j))
    exact ⟨by simp [ch.1],fun a b => by simpa using congrArg (F.τ i) (ch.2 a b)⟩

theorem Parameters.CubicFrame.rows_injective {P : Parameters} {d : Fin 4→ℂ}
    (F : Parameters.CubicFrame P d) : Function.Injective (cubicCharacterMatrix F.r F.τ d) := by
  intro i j eq
  by_contra ne
  have hz := F.orthogonal i j ne
  rw [←eq,F.diag] at hz
  exact F.nz _ hz

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))]

/-- A character row of either tensor lifts to a cover character with
double its original formal codegree. -/
theorem cubic_cover_row (hu : e 0=fusionUnitClass ℂ) (odd : Bool) (P : Parameters)
    (tab : P.tensor=if odd then signedTensor sd e else ordinaryTensor e)
    (d : Fin 4→ℂ) (ch : P.IsCharacter d) :
    ∃ χ : GrothendieckRing (Cover sd) →+* ℂ,
      (∀ b i,χ (GrothendieckRing.of (simpleClasses sd (b,e i)).rep)=(if odd && b then -1 else 1)*d i) ∧
      codegree χ=2*∑ i,d i^2 := by
  let w (i : SimpleClass C) := d (e.symm i)
  have coeff (i j l : Fin 4) : (P.tensor i j l:ℂ)=(signMultiplicity sd false (e i) (e j) (e l):ℂ)+
        (if odd then -1 else 1)*signMultiplicity sd true (e i) (e j) (e l) := by
    rw [tab]
    cases odd
    · change ((fusionMultiplicity ℂ (e i).rep (e j).rep (e l).rep:ℤ):ℂ)=_
      rw [←signMultiplicity_add sd];push_cast;simp
    · change ((signedCoefficient sd (e i) (e j) (e l)):ℂ)=_
      simp [signedCoefficient,sub_eq_add_neg]
  have prod (i j : SimpleClass C) : w i*w j=∑ l,((signMultiplicity sd false i j l:ℂ)+
        (if odd then -1 else 1)*signMultiplicity sd true i j l)*w l := by
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [←e.sum_comp]
    simpa [w,coeff] using ch.2 i j
  obtain ⟨χ,val⟩ := exists_cover_character sd odd w (by simp [w,←hu,ch.1]) prod
  have atLabel (b i) := val b (e i)
  simp only [w,Equiv.symm_apply_apply] at atLabel
  refine ⟨χ,atLabel,?_⟩
  let l := (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  rw [codegree,←l.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i,χ (GrothendieckRing.of (simpleClasses sd (true,e i)).rep)^2)+
    (∑ i,χ (GrothendieckRing.of (simpleClasses sd (false,e i)).rep)^2)=_
  simp only [atLabel]
  cases odd <;> simp [two_mul]

variable [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- The two cubic frames give a numbering of all eight constituents of
the induced positive unit by the ordinary and signed quadruples. -/
theorem cubic_induced_unit_spectrum (hu : e 0=fusionUnitClass ℂ)
    (P : Bool→Parameters) (tab : ∀ b,(P b).tensor=if b then signedTensor sd e else ordinaryTensor e)
    (d : Bool→Fin 4→ℂ) (ch : ∀ b,(P b).IsCharacter (d b))
    (F : ∀ b,Parameters.CubicFrame (P b) (d b)) :
    ∃ Z : Bool × Fin 4 ≃ ↥(inducedUnitSupport (C:=Cover sd)),∀ b i,
      cubicCentralDimension sd (Z (b,i)).1=(2*cubicCodegrees (F b).r (F b).τ (d b) i)⁻¹ := by
  let row (b) := cubicCharacterMatrix (F b).r (F b).τ (d b)
  let g (b) := cubicCodegrees (F b).r (F b).τ (d b)
  choose χ val cg using fun b i => cubic_cover_row sd e hu b (P b) (tab b) (row b i) ((F b).row_character (ch b) i)
  have code (b i) : codegree (χ b i)=2*g b i := by
    rw [cg]
    apply congrArg (2*·)
    simpa only [row,g,dotProduct,pow_two] using (F b).diag i
  let r (t : Bool × Fin 4) := χ t.1 t.2
  have sep (u v : Bool × Fin 4) (neq : u≠v) :
      ∃ l : SimpleClass (Cover sd),r u (GrothendieckRing.of l.rep)≠r v (GrothendieckRing.of l.rep) := by
    obtain ⟨b,i⟩ := u
    obtain ⟨c,j⟩ := v
    by_contra! h
    have one := h (simpleClasses sd (true,e 0))
    change χ b i _=χ c j _ at one
    rw [val,val,show row b i 0=1 from (F b).unit i,show row c j 0=1 from (F c).unit j] at one
    have same : b=c := by cases b <;> cases c <;> first | rfl | norm_num at one
    subst c
    apply neq
    apply congrArg (Prod.mk b)
    apply (F b).rows_injective
    funext k
    have eq := h (simpleClasses sd (false,e k))
    change χ b i _=χ b j _ at eq
    simpa [val,row] using eq
  let L := (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  have all (t : Bool × Fin 4) (j : SimpleClass (Cover sd)) :=
    congrArg (r t) (GrothendieckRing.of_iso (cover_selfDual sd j.rep).some.symm)
  have nz (t : Bool × Fin 4) : codegree (r t)≠0 :=
    (code t.1 t.2).trans_ne (mul_ne_zero (by norm_num) ((F t.1).nz t.2))
  obtain ⟨Z,dim⟩ := InducedUnit.constituents_of_characters (coverPivotal sd) (coverPivotal_spherical sd)
    (SelfDualSphericalization.coverFusionMultiplicity_comm sd) r (Fintype.card_congr L) all sep nz
  refine ⟨Z,fun b i => ?_⟩
  rw [cubicCentralDimension,←cover_dimension_eq_twice sd,dim]
  change _/codegree (χ b i)/_=_
  rw [code]
  have ne := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
  field_simp [ne,(F b).nz i,g]
  rfl

end CatLib.RankFour
