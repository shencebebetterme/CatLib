/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:05:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerAntipode

/-! # Hopf structure of Lusztig's specialization in characteristic zero

The two convolution laws hold on the generic quantum group. Their
values on the integral form can be computed using any integral tensor
representing the coproduct. Specializing that computation proves the
laws on the whole specialized algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open TensorProduct HopfAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] [CharZero k] (D : Datum k ι)
local notation "V" => U (generic D)
local notation "S" => Specialized D

private theorem transfer_convolution (f : V ⊗[Frac] V →ₗ[Frac] V) (g : S ⊗[k] S →ₗ[k] S)
    (op : integral D → integral D → integral D)
    (hf : ∀ a b : integral D, f (a.val ⊗ₜ[Frac] b.val) = (op a b).val)
    (hg : ∀ a b : integral D, g (specialize D a ⊗ₜ[k] specialize D b) = specialize D (op a b))
    (he : ∀ x, f (coproduct (generic D) x) = algebraMap Frac V (augmentation (generic D) x))
    (x : S) : g (specializedCoproduct D x) = algebraMap k S (specializedAugmentation D x) := by
  have lift (z : integral D ⊗[Coeff] integral D) :
      ∃ y : integral D, f (tensorMap D z) = y.val ∧
        g (specializeTensor D z) = specialize D y := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      exact ⟨op a b, by rw [tensorMap_tmul, hf], by rw [specializeTensor_tmul, hg]⟩
    | add a b ha hb =>
      obtain ⟨u,hu,hu'⟩ := ha
      obtain ⟨v,hv,hv'⟩ := hb
      exact ⟨u+v, by rw [map_add, map_add, hu, hv, Subalgebra.coe_add],
        by rw [map_add, map_add, hu', hv', map_add]⟩
  induction x using specialized_induction D with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx =>
    rw [map_smul, map_smul, hx, map_smul, smul_eq_mul, map_mul, Algebra.smul_def]
  | of_integral x =>
    obtain ⟨y,hy,hy'⟩ := lift (coproduct_integral D x).choose
    have h : tensorMap D (coproduct_integral D x).choose = coproduct (generic D) x.val :=
      (coproduct_integral D x).choose_spec
    rw [h, he] at hy
    have ey : y = algebraMap Coeff (integral D) (integralAugmentation D x) := by
      apply Subtype.ext
      change y.val = algebraMap Coeff V (integralAugmentation D x)
      rw [IsScalarTower.algebraMap_apply Coeff Frac V, integralAugmentation_val, hy]
    rw [specializedCoproduct_apply, deltaOnIntegral, hy', ey, specializedAugmentation_apply,
      Algebra.algebraMap_eq_smul_one, specialize_smul, map_one, Algebra.algebraMap_eq_smul_one]

/-- The divided-power Hopf algebra obtained by specializing the integral form. -/
instance hopfAlgebra : HopfAlgebra k S where
  antipode := specializedAntipode D
  mul_antipode_rTensor_comul := by
    apply LinearMap.ext
    exact transfer_convolution D
      (LinearMap.mul' Frac V ∘ₗ (antipode Frac).rTensor V)
      (LinearMap.mul' k S ∘ₗ (specializedAntipode D).rTensor S)
      (fun x y => integralAntipode D x * y)
      (fun _ _ => rfl)
      (fun x y => by
        rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          specializedAntipode_apply, map_mul])
      (fun x => mul_antipode_rTensor_comul_apply (R := Frac) x)
  mul_antipode_lTensor_comul := by
    apply LinearMap.ext
    exact transfer_convolution D
      (LinearMap.mul' Frac V ∘ₗ (antipode Frac).lTensor V)
      (LinearMap.mul' k S ∘ₗ (specializedAntipode D).lTensor S)
      (fun x y => x * integralAntipode D y)
      (fun _ _ => rfl)
      (fun x y => by
        rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          specializedAntipode_apply, map_mul])
      (fun x => mul_antipode_lTensor_comul_apply (R := Frac) x)

omit [CharZero k] in
theorem chevalley_integral (x : integral D) : chevalley (generic D) x.val ∈ integral D := by
  obtain ⟨x,hx⟩ := x
  change chevalley (generic D) x ∈ integral D
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨s,i,n,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · cases s with
      | pos =>
        rw [divided, root, map_smul, map_pow, E, chevalley_gen, reflect]
        exact (power D .neg i n).property
      | neg =>
        rw [divided, root, map_smul, map_pow, F, chevalley_gen, reflect]
        exact (power D .pos i n).property
    · rw [K, chevalley_gen]
      exact (torusInv D i).property
    · rw [Kinv, chevalley_gen]
      exact (torus D i).property
  | algebraMap c =>
    change (chevalley (generic D)).restrictScalars Coeff (algebraMap Coeff V c) ∈ integral D
    rw [AlgHom.commutes]
    exact (integral D).algebraMap_mem c
  | add x y _ _ hx hy => rw [map_add]; exact (integral D).add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact (integral D).mul_mem hx hy

omit [CharZero k] in
/-- The generic inverse `ω S ω` also preserves the integral form. -/
theorem integralAntipode_bijective : Function.Bijective (integralAntipode D) := by
  constructor
  · exact fun _ _ h => Subtype.ext ((QuantumGroup.hasBijectiveAntipode (generic D)).1
      (congrArg Subtype.val h))
  · intro x
    let c (y : integral D) : integral D := ⟨_, chevalley_integral D y⟩
    refine ⟨c (integralAntipode D (c x)), Subtype.ext ?_⟩
    exact (chevalley_involutive (generic D)).injective
      (chevalley_antipode_involutive (generic D) (chevalley (generic D) x.val))

/-- The specialized antipode is bijective, as required for rigid module categories. -/
theorem hasBijectiveAntipode : HasBijectiveAntipode k S := by
  let := (eval D.q).toAlgebra
  let e := LinearEquiv.ofBijective (integralAntipode D) (integralAntipode_bijective D)
  exact (e.baseChange Coeff k _ _).bijective

end CatLib.QuantumGroup.Lusztig
