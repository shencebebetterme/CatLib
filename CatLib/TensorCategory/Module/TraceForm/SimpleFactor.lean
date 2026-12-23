/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:55:59 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimpleAlgebraQuotient
public import CatLib.TensorCategory.Module.AlgebraExtension
public import CatLib.TensorCategory.Module.TraceForm.Factor

/-! # A simple two-sided summand is a simple algebra factor -/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule.AlgebraQuotient
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] {A : Mon C} {Y : Bimod A A}
    (p : Bimod.regular A ⟶ Y) [Epi p.hom]

def algebra : Mon C := letI := monObj p; Mon.mk Y.X

def quotient : A ⟶ algebra p := { hom := p.hom, isMonHom_hom := isMonHom p }

@[reassoc] theorem quotient_mul_right : Y.X ◁ p.hom ≫ mul p = Y.actRight := by
  let : Epi (p.hom ▷ A.X) := (tensorRight A.X).map_epi p.hom
  apply (cancel_epi (p.hom ▷ A.X)).mp
  rw [← MonoidalCategory.tensorHom_def_assoc,← mul_hom]
  exact p.right_act_hom

def factor (i : Y ⟶ Bimod.regular A) (spl : i.hom ≫ p.hom = 𝟙 Y.X) :
    AlgebraFactor A.X (algebra p).X where
  inc := i.hom
  proj := p.hom
  split := spl
  left := by
    change A.X ◁ i.hom ≫ μ[A.X] = p.hom ▷ Y.X ≫ mul p ≫ i.hom
    rw [quotient_mul_assoc]
    exact i.left_act_hom.symm
  right := by
    change i.hom ▷ A.X ≫ μ[A.X] = Y.X ◁ p.hom ≫ mul p ≫ i.hom
    rw [quotient_mul_right_assoc]
    exact i.right_act_hom.symm

def restrictQuotient {D : Mon C} (f : algebra p ⟶ D) : Y ⟶ extension (quotient p ≫ f) where
  hom := f.hom
  left_act_hom := by
    change Y.actLeft ≫ f.hom = A.X ◁ f.hom ≫ (p.hom ≫ f.hom) ▷ D.X ≫ μ[D.X]
    erw [← quotient_mul p,Category.assoc,show mul p ≫ f.hom =
      (f.hom ⊗ₘ f.hom) ≫ μ[D.X] from IsMonHom.mul_hom f.hom,
      tensorHom_def'_assoc,comp_whiskerRight,Category.assoc,whisker_exchange_assoc p.hom f.hom]
    rfl
  right_act_hom := by
    change Y.actRight ≫ f.hom = f.hom ▷ A.X ≫ D.X ◁ (p.hom ≫ f.hom) ≫ μ[D.X]
    erw [← quotient_mul_right p,Category.assoc,show mul p ≫ f.hom =
      (f.hom ⊗ₘ f.hom) ≫ μ[D.X] from IsMonHom.mul_hom f.hom,
      MonoidalCategory.tensorHom_def_assoc,whiskerLeft_comp,Category.assoc,
      whisker_exchange_assoc]
    rfl

theorem simple [Simple ((toActionModules A A).obj Y)] :
    Simple ((toActionModules (algebra p) (algebra p)).obj (Bimod.regular (algebra p))) := by
  apply simple_regular_of_quotients
  · intro z
    apply id_nonzero ((toActionModules A A).obj Y)
    apply Monad.Algebra.Hom.ext
    apply Monad.Algebra.Hom.ext
    exact z.eq_of_src _ _
  intro D f hf n
  let g := (toActionModules A A).map (restrictQuotient p f)
  have ng : g ≠ 0 := by
    intro zero
    have z : f.hom = 0 := congrArg (fun x => x.f.f) zero
    apply n
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_epi f.hom).mp (by rw [Category.comp_id,z,zero_comp])
  let : Mono g := mono_of_nonzero_from_simple ng
  let : Mono f.hom := (carrier A).map_mono g
  exact isIso_of_mono_of_epi f.hom

end CatLib.Bimodule.AlgebraQuotient
