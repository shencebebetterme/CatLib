/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:34:59 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSMatrix
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Centralizing objects of the twisted double

Monodromy preserves a pair of nonzero fluxes precisely when their degrees
commute. On such a block it is the tensor of two invertible linear operators.
It is the identity exactly when the operators are reciprocal scalars.
See Naidu, Nikshych and Witherspoon, *Fusion subcategories of representation
categories of twisted quantum doubles of finite groups*, §5.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedVec
open scoped TensorProduct
universe u
section Linear
variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Over a field v ⊗ w is nonzero whenever both v and w are nonzero. -/
theorem tmul_ne_zero_of_ne_zero (k : Type*) [Field k] [Module k V] [Module k W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[k] w ≠ 0 := by
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one k hw
  let T := (TensorProduct.rid k V).toLinearMap.comp (φ.lTensor V)
  intro h
  exact hv (by simpa [T,e] using congrArg T h)

/-- For nonzero vector spaces, f ⊗ g = id forces f = t id and g = t⁻¹ id. -/
theorem reciprocal_scalars_of_tensor_id [Nontrivial V] [Nontrivial W]
    (f : V ≃ₗ[k] V) (g : W ≃ₗ[k] W) (eq : ∀ v w, f v ⊗ₜ[k] g w = v ⊗ₜ[k] w) :
    ∃ t : kˣ, (∀ v, f v = (t : k) • v) ∧ (∀ w, g w = (↑t⁻¹ : k) • w) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one k ((map_ne_zero_iff g g.injective).mpr hw)
  let T := (TensorProduct.rid k V).toLinearMap.comp (φ.lTensor V)
  have hf (x : V) : f x = φ w • x := by simpa [T,e] using congrArg T (eq x w)
  have nz : φ w ≠ 0 := fun h =>
    (map_ne_zero_iff f f.injective).mpr hv (by rw [hf,h,zero_smul])
  refine ⟨Units.mk0 (φ w) nz, hf, fun y => ?_⟩
  obtain ⟨ψ,d⟩ := Module.Projective.exists_dual_eq_one k hv
  let U := (TensorProduct.lid k W).toLinearMap.comp (ψ.rTensor W)
  have hy : φ w • g y = y := by simpa [U,hf,d] using congrArg U (eq v y)
  exact (inv_smul_smul₀ nz (g y)).symm.trans (congrArg ((φ w)⁻¹ • ·) hy)

end Linear
namespace TwistedGradedVec
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  (X Y : Center (TwistedGradedVec ω h))
local notation "V" => ObjectProperty.FullSubcategory.obj (Sigma.fst X)
local notation "W" => ObjectProperty.FullSubcategory.obj (Sigma.fst Y)

/-- A degree a occurs in X when X_a is nonzero. -/
abbrev HasFlux (a : G) := Nontrivial ((V).obj ⟨a⟩)

/-- At a commuting pair ab = ba, the operator r_b on X_a acts as t id. -/
def ActsBy {a b : G} (p : a*b=b*a) (t : kˣ) : Prop :=
  ∀ v, centralTransport X b p v = (t : k) • v

variable {X Y} {a b : G}

/-- The scalar of a transport on a nonzero flux is unique. -/
theorem ActsBy.unique {p : a*b=b*a} {s t : kˣ} (hs : ActsBy X p s) (ht : ActsBy X p t)
    (ha : HasFlux X a) : s = t := by
  obtain ⟨v,hv⟩ := exists_ne (0 : (V).obj ⟨a⟩)
  exact Units.ext (smul_left_injective k hv ((hs v).symm.trans (ht v)))

theorem commute_of_centralizes (e : Centralizes X Y) (ha : HasFlux X a) (hb : HasFlux Y b) :
    a*b=b*a := by
  obtain ⟨v,hv⟩ := exists_ne (0 : (V).obj ⟨a⟩)
  obtain ⟨w,hw⟩ := exists_ne (0 : (W).obj ⟨b⟩)
  let c := rightConjugation b a
  have p : a*b=b*c := ConjugationAction.target_eq a b
  by_contra hne
  have ne : c ≠ a := fun eq => hne (p.trans (congrArg (b * ·) eq))
  have eq : monodromyFiber X Y (a*b) (pureTensor V W rfl v w) = pureTensor V W rfl v w := by
    unfold monodromyFiber
    rw [show (doubleBraiding X Y).hom = 𝟙 _ from e]
    rfl
  rw [monodromy_pure X Y rfl p (ConjugationAction.target_eq b c)] at eq
  have z := congrArg (convolutionπ V W (rfl : a*b=a*b)) eq
  rw [convolutionπ_pure_of_ne V W _ _ ne,convolutionπ_pure] at z
  exact tmul_ne_zero_of_ne_zero k hv hw z.symm

/-- Two central graded spaces centralize one another precisely when every
nonzero flux pair commutes and their transports act by reciprocal scalars. -/
theorem centralizes_iff_flux :
    Centralizes X Y ↔ ∀ a b : G, HasFlux X a → HasFlux Y b →
      ∃ (p : a*b=b*a) (t : kˣ), ActsBy X p t ∧ ActsBy Y p.symm t⁻¹ := by
  constructor
  · intro e a b ha hb
    have p := commute_of_centralizes e ha hb
    refine ⟨p, reciprocal_scalars_of_tensor_id (centralTransport X b p)
      (centralTransport Y a p.symm) ?_⟩
    intro v w
    have eq := monodromy_pure X Y rfl p p.symm v w
    unfold monodromyFiber at eq
    rw [show (doubleBraiding X Y).hom = 𝟙 _ from e] at eq
    exact convolutionι_injective V W (rfl : a*b=a*b) eq.symm
  · intro cond
    apply Center.ext
    apply ObjectProperty.hom_ext (IsFinite k G)
    apply homogeneousTensor_ext V W
    intro a b v w
    change monodromyFiber X Y (a*b) (pureTensor V W rfl v w) = pureTensor V W rfl v w
    by_cases hv : v = 0
    · simp [hv]
    by_cases hw : w = 0
    · simp [hw]
    obtain ⟨p,t,r,s⟩ := cond a b ⟨v,0,hv⟩ ⟨w,0,hw⟩
    rw [monodromy_pure X Y rfl p p.symm,r v,s w,pureTensor_smul_left,
      pureTensor_smul_right,smul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]

end TwistedGradedVec
end CatLib
