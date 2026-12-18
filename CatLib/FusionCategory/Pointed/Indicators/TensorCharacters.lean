/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:51:57 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinCharacterHom
public import CatLib.Models.GradedVec.Twist.ConjugationTensor

/-! # Tensor products of inverse-transport characters -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false

attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  (X Y : Center (TwistedGradedVec ω h))
local notation "V" => ObjectProperty.FullSubcategory.obj (Sigma.fst X)
local notation "W" => ObjectProperty.FullSubcategory.obj (Sigma.fst Y)
local notation "γ" => conjugationCochain ω

theorem inverse_block {a b g : G} (p : a*b=g) (x : G) (q : g*x=x*g) :
    LinearMap.trace k _ (convolutionBlock V W p (centralTransport (X ⊗ Y) x q).symm.toLinearMap) =
      (γ x a b : k)⁻¹ * (inverseFluxCharacter X a x * inverseFluxCharacter Y b x) := by
  subst g
  by_cases ha : a*x=x*a
  · have hb : b*x=x*b := by
      apply mul_left_cancel (a := a)
      rw [← mul_assoc,q,← mul_assoc,← ha,mul_assoc]
    have e : convolutionBlock V W (show a*b=a*b from rfl)
          (centralTransport (X ⊗ Y) x q).symm.toLinearMap =
        (γ x a b : k)⁻¹ • TensorProduct.map (centralTransport X x ha).symm.toLinearMap
          (centralTransport Y x hb).symm.toLinearMap := by
      apply TensorProduct.ext'
      intro v w
      have eq : (centralTransport (X ⊗ Y) x q).symm (pureTensor V W rfl v w) =
          (γ x a b : k)⁻¹ • pureTensor V W rfl ((centralTransport X x ha).symm v)
            ((centralTransport Y x hb).symm w) := by
        apply (centralTransport (X ⊗ Y) x q).injective
        rw [LinearEquiv.apply_symm_apply,map_smul,centralTransport_tensor X Y x ha hb,
          LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,inv_smul_smul₀ (γ x a b).ne_zero]
      change convolutionπ V W rfl ((centralTransport (X ⊗ Y) x q).symm
        (pureTensor V W rfl v w)) = _
      rw [eq,map_smul,convolutionπ_pure,LinearMap.smul_apply,TensorProduct.map_tmul]
      rfl
    rw [e,map_smul,smul_eq_mul,LinearMap.trace_tensorProduct',inverseFluxCharacter,
      dite_eq_left ha,inverseFluxCharacter,dite_eq_left hb]
  · let c := MulAut.conj x a
    let d := MulAut.conj x b
    have hc : c*x=x*a := ConjugationAction.source_eq x a
    have hd : d*x=x*b := ConjugationAction.source_eq x b
    have ne : c ≠ a := fun e => ha (e ▸ hc)
    have e : c*d = a*b := by
      apply mul_right_cancel (b := x)
      rw [mul_assoc,hd,← mul_assoc,hc,mul_assoc,q]
    have off : convolutionBlock V W (show a*b=a*b from rfl)
        (centralTransport (X ⊗ Y) x q).symm.toLinearMap = 0 := by
      apply TensorProduct.ext'
      intro v w
      have eq (c d : G) (hc : c*x=x*a) (hd : d*x=x*b) (e : c*d=a*b) :
          (centralTransport (X ⊗ Y) x q).symm (pureTensor V W rfl v w) =
          (γ x c d : k)⁻¹ • pureTensor V W e ((centralTransport X x hc).symm v)
            ((centralTransport Y x hd).symm w) := by
        apply (centralTransport (X ⊗ Y) x q).injective
        rw [LinearEquiv.apply_symm_apply,map_smul]
        have aux (g : G) (p : c*d=g) (q : g*x=x*(a*b)) :
            centralTransport (X ⊗ Y) x q (pureTensor V W p ((centralTransport X x hc).symm v)
              ((centralTransport Y x hd).symm w)) = (γ x c d : k) • pureTensor V W rfl v w := by
          subst g
          rw [centralTransport_tensor X Y x hc hd,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
        rw [aux _ e q,inv_smul_smul₀ (γ x c d).ne_zero]
      change convolutionπ V W rfl ((centralTransport (X ⊗ Y) x q).symm
        (pureTensor V W rfl v w)) = 0
      rw [eq c d hc hd e,map_smul,convolutionπ_pure_of_ne V W _ _ ne,smul_zero]
    rw [off,map_zero,inverseFluxCharacter,dite_eq_right ha,zero_mul,mul_zero]

theorem inverse_tensor [Fintype G] (g x : G) :
    inverseFluxCharacter (X ⊗ Y) g x =
      ∑ a : G, (γ x a (a⁻¹*g) : k)⁻¹ *
        (inverseFluxCharacter X a x * inverseFluxCharacter Y (a⁻¹*g) x) := by
  unfold inverseFluxCharacter
  split
  · rename_i p
    let (a : G) : Module.Finite k ((V).obj ⟨a⟩) := X.1.property.2 a
    let (a : G) : Module.Finite k ((W).obj ⟨a⟩) := Y.1.property.2 a
    let : Module.Finite k (((V) ⊗ (W)).obj ⟨g⟩) := (X ⊗ Y).1.property.2 g
    erw [trace_convolution V W g]
    exact Finset.sum_congr rfl fun a _ => inverse_block X Y (mul_inv_cancel_left a g) x p
  · rename_i p
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    split
    · rename_i ha
      split
      · rename_i hb
        have e := (show Commute a x from ha).mul_left (show Commute (a⁻¹*g) x from hb)
        rw [mul_inv_cancel_left] at e
        exact (p e.eq).elim
      · rw [mul_zero,mul_zero]
    · rw [zero_mul,mul_zero]

end CatLib.TwistedGradedVec
