/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:51:24 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Local
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # The two channels in a Fibonacci square

Split the square without choosing any gauge. Schur's lemma leaves
one coefficient at the tensor unit and a two by two matrix at the
generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory MonoidalPreadditive
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

open Limits Semisimple

/-- The initial gauge, before imposing the pentagon. -/
structure Split (A : C) where
  cup : 𝟙_ C ⟶ A ⊗ A
  cap : A ⊗ A ⟶ 𝟙_ C
  tr : A ⟶ A ⊗ A
  mul : A ⊗ A ⟶ A
  cup_cap : cup ≫ cap = 𝟙 _
  tr_mul : tr ≫ mul = 𝟙 _
  cup_mul : cup ≫ mul = 0
  tr_cap : tr ≫ cap = 0
  total : cap ≫ cup + mul ≫ tr = 𝟙 _

namespace Split
variable {A : C}

def ofIso (e : A ⊗ A ≅ (𝟙_ C) ⊞ A) : Split A where
  cup := biprod.inl ≫ e.inv
  cap := e.hom ≫ biprod.fst
  tr := biprod.inr ≫ e.inv
  mul := e.hom ≫ biprod.snd
  cup_cap := by simp
  tr_mul := by simp
  cup_mul := by simp
  tr_cap := by simp
  total := by
    rw [Category.assoc,Category.assoc,← Preadditive.comp_add,← Category.assoc biprod.fst,
      ← Category.assoc biprod.snd,← Preadditive.add_comp,biprod.total]
    simp

variable (S : Split A)

def l : A ⟶ (A ⊗ A) ⊗ A := (λ_ A).inv ≫ S.cup ▷ A
def r : A ⟶ (A ⊗ A) ⊗ A := (ρ_ A).inv ≫ A ◁ S.cup ≫ (α_ A A A).inv
def ll : A ⟶ (A ⊗ A) ⊗ A := S.tr ≫ S.tr ▷ A
def rr : A ⟶ (A ⊗ A) ⊗ A := S.tr ≫ A ◁ S.tr ≫ (α_ A A A).inv
def proj : (A ⊗ A) ⊗ A ⟶ A := S.cap ▷ A ≫ (λ_ A).hom

theorem l_proj : S.l ≫ S.proj = 𝟙 _ := by
  simp [l,proj,← comp_whiskerRight_assoc,S.cup_cap]
theorem ll_proj : S.ll ≫ S.proj = 0 := by
  simp [ll,proj,← comp_whiskerRight_assoc,S.tr_cap]

/-- Five coefficients before normalization. -/
structure MatrixData (S : Split A) where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  u : ℂ
  move : S.r = a • S.l + b • S.ll
  stay : S.rr = c • S.l + d • S.ll
  unit : S.cup ≫ A ◁ S.tr ≫ (α_ A A A).inv = u • (S.cup ≫ S.tr ▷ A)

variable [Simple A] (dim : fusionFPDim ℂ A = φ)

local instance simpleOne : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ

include dim

theorem to_unit (f : A ⟶ 𝟙_ C) : f = 0 := by
  by_contra h
  let := isIso_of_hom_simple h
  have a := fusionFPDim_iso ℂ (asIso f)
  rw [dim,fusionFPDim_unit] at a
  exact Real.one_lt_goldenRatio.ne a.symm

theorem from_unit (f : 𝟙_ C ⟶ A) : f = 0 := by
  by_contra h
  let := isIso_of_hom_simple h
  have a := fusionFPDim_iso ℂ (asIso f)
  rw [dim,fusionFPDim_unit] at a
  exact Real.one_lt_goldenRatio.ne a

theorem cup_span (f : 𝟙_ C ⟶ A ⊗ A) : ∃ z : ℂ, f = z • S.cup := by
  refine ⟨simpleScalar ℂ _ (f ≫ S.cap),?_⟩
  have h := f ≫= S.total
  rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,from_unit dim (f ≫ S.mul),zero_comp,
    add_zero,Category.comp_id] at h
  rw [← simpleScalar_smul_id ℂ (f ≫ S.cap),Linear.smul_comp,Category.id_comp] at h
  exact h.symm

theorem cap_span (f : A ⊗ A ⟶ 𝟙_ C) : ∃ z : ℂ, f = z • S.cap := by
  refine ⟨simpleScalar ℂ _ (S.cup ≫ f),?_⟩
  have h := S.total =≫ f
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,to_unit dim (S.tr ≫ f),comp_zero,
    add_zero,Category.id_comp] at h
  rw [← simpleScalar_smul_id ℂ (S.cup ≫ f),Linear.comp_smul,Category.comp_id] at h
  exact h.symm

theorem tr_span (f : A ⟶ A ⊗ A) : ∃ z : ℂ, f = z • S.tr := by
  refine ⟨simpleScalar ℂ _ (f ≫ S.mul),?_⟩
  have h := f ≫= S.total
  rw [Preadditive.comp_add,← Category.assoc,← Category.assoc,to_unit dim (f ≫ S.cap),zero_comp,
    zero_add,Category.comp_id] at h
  rw [← simpleScalar_smul_id ℂ (f ≫ S.mul),Linear.smul_comp,Category.id_comp] at h
  exact h.symm

omit [Simple A] dim in
theorem resolve {X Y : C} (f : Y ⟶ (A ⊗ A) ⊗ X) :
    f = ((f ≫ S.cap ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ S.cup ▷ X) +
      ((f ≫ S.mul ▷ X) ≫ S.tr ▷ X) := by
  have h := f ≫= congrArg (fun g => g ▷ X) S.total
  simpa only [add_whiskerRight,comp_whiskerRight,id_whiskerRight,Preadditive.comp_add,
    Category.comp_id,Category.assoc,Iso.hom_inv_id_assoc] using h.symm

theorem expand (f : A ⟶ (A ⊗ A) ⊗ A) : ∃ a b : ℂ, f = a • S.l + b • S.ll := by
  obtain ⟨b,hb⟩ := S.tr_span dim (f ≫ S.mul ▷ A)
  refine ⟨simpleScalar ℂ _ (f ≫ S.proj),b,?_⟩
  have h := S.resolve f
  rw [hb,← simpleScalar_smul_id ℂ (f ≫ S.cap ▷ A ≫ (λ_ A).hom)] at h
  simpa only [l,ll,proj,Category.assoc,Linear.smul_comp,Category.id_comp] using h

theorem data : Nonempty (MatrixData S) := by
  obtain ⟨a,b,h⟩ := S.expand dim S.r
  obtain ⟨c,d,g⟩ := S.expand dim S.rr
  let f := S.cup ≫ A ◁ S.tr ≫ (α_ A A A).inv
  obtain ⟨u,r⟩ := S.cup_span dim (f ≫ S.mul ▷ A)
  refine ⟨a,b,c,d,u,h,g,?_⟩
  have t := S.resolve f
  rw [from_unit dim (f ≫ S.cap ▷ A ≫ (λ_ A).hom),r,zero_comp,zero_add,Linear.smul_comp] at t
  exact t

end Split
end CatLib.Fibonacci
