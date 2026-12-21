/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:29:47 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Cyclic

/-! # Failure of naturality for the swap cohomology of finite abelian groups -/
@[expose] public section
noncomputable section
namespace CatLib.SwapCohomology
open scoped TensorProduct
open TensorProduct
universe u
variable {B D E : Type u} [AddCommGroup B] [AddCommGroup D] [AddCommGroup E]

def torsionMap (f : B →+ D) : torsion B →+ torsion D :=
  (f.comp (torsion B).subtype).codRestrict _ fun x => by
    change f x.val + f x.val = 0
    rw [← map_add,show x.val + x.val = 0 from x.property,map_zero]

def twice (B : Type u) [AddCommGroup B] : B →+ B := AddMonoidHom.id B + AddMonoidHom.id B

/-- Degree zero Tate cohomology for the trivial action. -/
abbrev modTwo (B : Type u) [AddCommGroup B] := B ⧸ (twice B).range

def modTwoMap (f : B →+ D) : modTwo B →+ modTwo D :=
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_add f x x).symm⟩)

def inclusion : ZMod 2 →+ ZMod 4 where
  toFun x := x.val * 2
  map_zero' := by decide
  map_add' := by decide

def reduction : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem two_tensor : (2 : ZMod 4) ⊗ₜ[ℤ] (2 : ZMod 4) = 0 := by
  rw [← cyclic_tensor ((2 : ZMod 4) ⊗ₜ[ℤ] (2 : ZMod 4)),LinearMap.mul'_apply,show (2 : ZMod 4)*2=0 by decide,zero_tmul]

/-- Example B.1.3 sends a nonzero class to zero, even before passing to boundaries. -/
theorem diagonal_counterexample :
    ∃ x : torsion (ZMod 4), x ≠ 0 ∧ diagonal x = 0 :=
  ⟨⟨2,show (2 : ZMod 4)+2=0 by decide⟩, fun h =>
    (by decide : (2 : ZMod 4) ≠ 0) (congrArg Subtype.val h),Subtype.ext two_tensor⟩

theorem inclusion_zero (x : H (ZMod 2)) : induced inclusion x = 0 := by
  induction x using QuotientAddGroup.induction_on with | _ t =>
  change QuotientAddGroup.mk (skewMap inclusion t) = (0 : H (ZMod 4))
  suffices h : skewMap inclusion t = 0 by rw [h]; rfl
  apply Subtype.ext
  change squareMap inclusion t.val = 0
  rw [skew_eq t,squareMap_tmul]
  have h : ∀ i, inclusion i = 0 ∨ inclusion i = 2 := by decide
  rcases h (coordinate t).val with e|e
  · rw [e,zero_tmul]
  · rw [e,show inclusion 1 = 2 by decide,two_tensor]

theorem reduction_zero (x : H (ZMod 4)) : induced reduction x = 0 := by
  induction x using QuotientAddGroup.induction_on with | _ t =>
  change QuotientAddGroup.mk (skewMap reduction t) = (0 : H (ZMod 2))
  suffices h : skewMap reduction t = 0 by rw [h]; rfl
  apply Subtype.ext
  change squareMap reduction t.val = 0
  have h : ∀ i, i+i=0 → reduction i = 0 := by decide
  rw [skew_eq t,squareMap_tmul,h _ (coordinate t).property,zero_tmul]

theorem no_natural_torsion
    (e : torsion (ZMod 2) ≃+ H (ZMod 2)) (d : torsion (ZMod 4) ≃+ H (ZMod 4)) :
    ∃ x, d (torsionMap inclusion x) ≠ induced inclusion (e x) := by
  refine ⟨⟨1,show (1 : ZMod 2)+1=0 by decide⟩,?_⟩
  rw [inclusion_zero,ne_eq,map_eq_zero_iff _ d.injective]
  exact fun h => (by decide : inclusion 1 ≠ 0) (congrArg Subtype.val h)

theorem no_natural_modTwo
    (e : modTwo (ZMod 4) ≃+ H (ZMod 4)) (d : modTwo (ZMod 2) ≃+ H (ZMod 2)) :
    ∃ x, d (modTwoMap reduction x) ≠ induced reduction (e x) := by
  refine ⟨QuotientAddGroup.mk (1 : ZMod 4),?_⟩
  rw [reduction_zero,ne_eq,map_eq_zero_iff _ d.injective]
  change ¬ (QuotientAddGroup.mk (reduction 1) : modTwo (ZMod 2)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  rintro ⟨x,h⟩
  exact (by decide : ∀ i : ZMod 2, i+i ≠ reduction 1) x h

end CatLib.SwapCohomology
