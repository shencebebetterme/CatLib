/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:39:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.PartialTrace
public import CatLib.HopfAlgebra.Indicators.IntegralPair

/-! # Convolution recursion for closed strands in a representation -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.Integrals
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open Coalgebra WithConv
omit [FiniteDimensional k H] in
private theorem tensor_sum (X W : FiniteModuleRep k H) (h : H) {ι : Type*}
    (r : Coalgebra.Repr k h ι) (x : X.V) (w : W.V) :
    (tensor X W).ρ h (x ⊗ₜ[k] w) =
      ∑ i ∈ r.index, X.ρ (r.left i) x ⊗ₜ[k] W.ρ (r.right i) w := by
  rw [tensor_ρ_apply_tmul, ← r.eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable (X W : FiniteModuleRep k H) (g : W ⊗ X ⟶ X ⊗ W)

def strand (h : H) (x : X.V) : W.V →ₗ[k] X.V ⊗[k] W.V :=
  (X ⊗ W).ρ h ∘ₗ g.hom.hom ∘ₗ (TensorProduct.mk k W.V X.V).flip x

/-- Close W after acting on the output of g. -/
def operator : WithConv (H →ₗ[k] Module.End k X.V) :=
  toConv {
    toFun h := {
      toFun x := close k X.V W.V (strand k H X W g h x)
      map_add' x y := by simp only [strand, map_add, LinearMap.comp_add]
      map_smul' c x := by simp only [strand, map_smul, LinearMap.comp_smul, RingHom.id_apply] }
    map_add' a b := by
      apply LinearMap.ext
      intro x
      simp only [strand, LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_comp,
        LinearMap.add_apply]
    map_smul' c a := by
      apply LinearMap.ext
      intro x
      simp only [strand, LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_comp,
        LinearMap.smul_apply, RingHom.id_apply] }

omit [FiniteDimensional k H] in
private theorem strand_step (h : H) {ι : Type*} (r : Coalgebra.Repr k h ι) (x : X.V) :
    strand k H X (X ⊗ W) ((α_ X W X).hom ≫ X ◁ g) h x =
      ∑ i ∈ r.index, TensorProduct.map (X.ρ (r.left i)) (strand k H X W g (r.right i) x) := by
  refine TensorProduct.ext' fun y w => ?_
  erw [LinearMap.sum_apply]
  exact (tensor_sum k H X (X ⊗ W) h r y (g.hom.hom (w ⊗ₜ[k] x))).trans
    (Finset.sum_congr rfl fun _ _ => rfl)

omit [FiniteDimensional k H] in
theorem operator_step :
    operator k H X (X ⊗ W) ((α_ X W X).hom ≫ X ◁ g) =
      toConv X.ρ.toLinearMap * operator k H X W g := by
  apply WithConv.ext
  apply LinearMap.ext
  intro h
  rw [(ℛ k h).convMul_apply]
  apply LinearMap.ext
  intro x
  change close k X.V (X.V ⊗[k] W.V) (strand k H X (X ⊗ W) _ h x) = _
  rw [strand_step k H X W g h (ℛ k h), map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => close_step k X.V W.V _ _

omit [FiniteDimensional k H] in
theorem operator_start :
    operator k H X (𝟙_ _) ((λ_ X).hom ≫ (ρ_ X).inv) = toConv X.ρ.toLinearMap := by
  apply WithConv.ext
  apply LinearMap.ext
  intro h
  apply LinearMap.ext
  intro x
  change close k X.V k (strand k H X (𝟙_ _) _ h x) = X.ρ h x
  rw [close_unit]
  have e := (ρ_ X).hom.comm h ((ρ_ X).inv.hom.hom x)
  change TensorProduct.rid k X.V ((X ⊗ 𝟙_ _).ρ h ((ρ_ X).inv.hom.hom ((1 : k) • x))) = _
  rw [one_smul]
  exact e.trans (congrArg (X.ρ h) ((TensorProduct.rid k X.V).apply_symm_apply x))

omit [FiniteDimensional k H] in
theorem operator_shift (n : ℕ) :
    operator k H X (word X n W) (shift n g) =
      toConv X.ρ.toLinearMap ^ n * operator k H X W g := by
  induction n generalizing W with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    exact (ih (X ⊗ W) ((α_ X W X).hom ≫ X ◁ g)).trans (by rw [operator_step, pow_succ, mul_assoc])

omit [FiniteDimensional k H] in
theorem operator_power (n : ℕ) (h : H) (x : X.V) :
    (operator k H X (word X n (𝟙_ _)) (shift n ((λ_ X).hom ≫ (ρ_ X).inv))).ofConv h x =
      X.ρ (power k H (n+1) h) x := by
  rw [operator_shift, operator_start, ← pow_succ]
  exact congrArg (fun f : WithConv (H →ₗ[k] Module.End k X.V) => f.ofConv h x)
    (map_pow X.ρ.convPostcomp (toConv LinearMap.id) (n+1)).symm

end CatLib.HopfIndicator
