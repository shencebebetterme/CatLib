/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:30:49 +08:00
-/
module

public import CatLib.Models.Haagerup.Channels
public import CatLib.FusionCategory.TwoSummandAlgebra.Separable

/-! # The algebra 1 ⊕ ρ in the complex Haagerup category -/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity Rules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
local notation "V" => GradedVec.line ℂ (3 : Label)
local notation "v" => lineOne (k:=ℂ) (3 : Label)

open CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts

theorem s_lt : s < 1 := by
  have h := s_pos
  nlinarith [s_square]

theorem u_ne : u ≠ 0 := by
  have h : 0 < 1 - s := sub_pos.mpr s_lt
  exact div_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr s_pos).ne')
    (by exact_mod_cast h.ne')

theorem cap_ne : cap ≠ 0 := by
  intro z
  have e := cap_apply
  have ne : rules.unitGenerator (k:=ℂ) ≠ 0 := by
    intro h
    have r := rules.unitCoeff_generator (k:=ℂ)
    rw [h,map_zero] at r
    exact zero_ne_one r
  rw [z,component_zero_apply] at e
  exact smul_ne_zero u_ne ne e.symm

private theorem entry0 : G 3 3 3 0 3 3 = 1 := by
  rw [G,symbol,num,show entry 3 3 3 0 3 3 = .one by decide]
  simp [Entry.num]

private theorem balance (y : Label) (h : allows 3 3 y) :
    G 3 3 3 3 0 y * u + G 3 3 3 3 3 y =
      (if y = 0 then u else 0) + (if y = 3 then 1 else 0) := by
  have fst : ∀ y : Label, allows 3 3 y →
      entry 3 3 3 3 0 y = if y = 0 then .vacuum else .mixed := by decide +kernel
  have snd : ∀ y : Label, allows 3 3 y →
      entry 3 3 3 3 3 y = if y = 0 then .mixed else if y = 3 then .diag else .off := by
    decide +kernel
  have nz : 1 - (s:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr s_lt).ne'
  have rt : (Real.sqrt s:ℂ)^2 = (s:ℂ) := by exact_mod_cast Real.sq_sqrt s_pos.le
  have sq : (s:ℂ)^2 = 1 - 3*(s:ℂ) := by exact_mod_cast s_square
  simp only [G,symbol,num,fst y h,snd y h,u]
  split_ifs
  all_goals
    norm_num [Entry.num,Coeff.value,Coeff.realPart,Coeff.ground]
    field_simp
    first | ring1 | grind

private theorem right_ext {d : Label}
    {f g : rho ⊗ (rho ⊗ rho) ⟶ (GradedVec.line ℂ d : Category)}
    (h : ∀ y : Label, allows 3 3 y → allows 3 y d →
      component f d (right d y) = component g d (right d y)) : f = g := by
  apply FusionChannels.hom_ext
  intro i
  by_cases p : d = i
  · subst i
    exact rules.rightVector_ext 3 3 3 d h
  · ext x
    exact @Subsingleton.elim _ (GradedVec.line_off ℂ p) _ _

private theorem comp {X Y Z : Category} (f : X ⟶ Y) (g : Y ⟶ Z) (d : Label) (x : Fiber X d) :
    component (f ≫ g) d x = component g d (component f d x) := rfl

private theorem add {X Y : Category} (f g : X ⟶ Y) (d : Label) (x : Fiber X d) :
    component (f + g) d x = component f d x + component g d x := rfl

theorem scalar : trivalent ▷ rho ≫ cap = (α_ rho rho rho).hom ≫ rho ◁ trivalent ≫ cap := by
  apply (cancel_epi (α_ rho rho rho).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply right_ext (d:=0)
  intro y _ hy
  have one : ∀ z : Label, allows 3 z 0 → z = 3 := by decide +kernel
  rw [one y hy,component_comp,move,map_sum]
  rw [Finset.sum_eq_single 3]
  · erw [map_smul,entry0,one_smul,comp,comp,left_tri,right_tri]
  · intro x _ hx
    erw [map_smul,comp,left_tri,ite_eq_right hx,map_zero,smul_zero]
  · simp

theorem vector : cap ▷ rho ≫ (λ_ rho).hom + trivalent ▷ rho ≫ trivalent =
    (α_ rho rho rho).hom ≫ (rho ◁ cap ≫ (ρ_ rho).hom + rho ◁ trivalent ≫ trivalent) := by
  apply (cancel_epi (α_ rho rho rho).inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply right_ext (d:=3)
  intro y h _
  rw [component_comp,move,map_sum]
  have e (x : Label) :
      component (cap ▷ rho ≫ (λ_ rho).hom + trivalent ▷ rho ≫ trivalent) 3 (left 3 x) =
        (if x = 0 then u • v else 0) + if x = 3 then v else 0 := by
    erw [add,left_cap,comp,left_tri,apply_ite (component trivalent 3),tri_apply,map_zero]
  erw [add,right_cap,comp,right_tri,apply_ite (component trivalent 3),tri_apply,map_zero]
  conv_lhs =>
    arg 2
    ext x
    erw [map_smul,e]
  simp only [smul_add,smul_ite,smul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,smul_smul]
  simpa [add_smul,ite_smul] using congrArg (· • v) (balance y h)

instance rho_simple : Simple rho := GradedVec.simple_line ℂ (3:Label)

theorem distinct : ¬ Nonempty (rho ≅ 𝟙_ Category) := by
  rintro ⟨e⟩
  have eq : labels 3 = labels 0 := by
    let := GradedVec.simple_line ℂ (0:Label)
    exact SimpleClass.of_eq_iff.mpr (show Nonempty (V ≅ GradedVec.line ℂ (0:Label)) from ⟨e⟩)
  exact (by decide : (3:Label) ≠ 0) (labels.injective eq)

instance fusionStructure : FusionCategory ℂ Category := FusionCategory.ofExisting ℂ Category

def algebra : Mon Category :=
  letI := TwoSummandAlgebra.algebra (C:=Category) (J:=rho) cap trivalent scalar vector
  ⟨(𝟙_ Category) ⊞ rho⟩

theorem separable : IsSeparableAlgebraObject algebra.X :=
  TwoSummandAlgebra.separable (C:=Category) (J:=rho) distinct cap trivalent cap_ne scalar vector

instance regular_simple : Simple (RightModules.regular algebra.X) :=
  TwoSummandAlgebra.simple_regular (C:=Category) (J:=rho) distinct cap trivalent cap_ne scalar vector

end CatLib.Haagerup
