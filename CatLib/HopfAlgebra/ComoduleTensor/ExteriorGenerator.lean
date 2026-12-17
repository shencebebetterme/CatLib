/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:52 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.RegularGenerator
public import CatLib.HopfAlgebra.ComoduleTensor.Exterior
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.CategoryTheory.Abelian.DeligneHomTensor

/-! # Exterior products of regular comodule generators

The unit vectors give a single generator over the dual of the tensor
coalgebra. Evaluation on this vector intertwines the exterior action on
morphisms with the ordinary tensor product of vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteRightComodule
open CategoryTheory Limits WithConv finiteRational RightCoaction
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
    [AddCommGroup B] [Module k B] [Coalgebra k B]

omit [Coalgebra k A] [Coalgebra k B] in
private lemma contract_interleave {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a : A →ₗ[k] k) (b : B →ₗ[k] k)
    (z : V ⊗[k] A) (w : W ⊗[k] B) :
    contract _ (FiniteDual.pair a b) (interleave z w) =
      contract _ a z ⊗ₜ[k] contract _ b w := by
  induction z with
  | tmul x c =>
    induction w with
    | tmul y d =>
      simp only [interleave_tmul, contract_tmul, FiniteDual.pair_tmul,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]
      rw [smul_comm]
    | add w t hw ht => simp [hw, ht, TensorProduct.tmul_add]
  | add z t hz ht => simp [hz, ht, TensorProduct.add_tmul]

variable {P : FiniteRightComodule k A} {Q : FiniteRightComodule k B}

/-- Pure dual tensors act on the two factors independently. -/
theorem exterior_smul (x : P.obj) (y : Q.obj) (a : WithConv (A →ₗ[k] k))
    (b : WithConv (B →ₗ[k] k)) :
    exteriorEquiv P Q (toConv (FiniteDual.pair a.ofConv b.ofConv) •
      (exteriorEquiv P Q).symm (x ⊗ₜ[k] y)) = (a • x) ⊗ₜ[k] (b • y) := by
  let ρ := P.coaction.exterior Q.coaction
  let z := (exteriorEquiv P Q).symm (x ⊗ₜ[k] y)
  rw [← contract_coact (WithConv.linearEquiv k ((A ⊗[k] B) →ₗ[k] k)) (exterior P Q)]
  change (exteriorEquiv P Q).toLinearMap
    (contract _ (FiniteDual.pair a.ofConv b.ofConv) ((exterior P Q).coaction.coact z)) = _
  rw [← contract_rTensor, show (exteriorEquiv P Q).toLinearMap.rTensor _
      ((exterior P Q).coaction.coact z) = ρ.coact (x ⊗ₜ[k] y) from
    (ρ.underlyingEquiv_coact z).trans (congrArg ρ.coact
      ((exteriorEquiv P Q).apply_symm_apply _))]
  rw [show ρ.coact (x ⊗ₜ[k] y) = interleave (P.coaction.coact x) (Q.coaction.coact y) from rfl,
    contract_interleave]
  exact congrArg₂ (TensorProduct.tmul k)
    (contract_coact (WithConv.linearEquiv k (A →ₗ[k] k)) P a x)
    (contract_coact (WithConv.linearEquiv k (B →ₗ[k] k)) Q b y)

namespace IsRegularGenerator
variable {x : P.obj} {y : Q.obj} (hx : IsRegularGenerator (P := P) x)
    (hy : IsRegularGenerator (P := Q) y)

include hx in
theorem finrank [FiniteDimensional k A] : Module.finrank k P.obj = Module.finrank k A := by
  let e := LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (WithConv (A →ₗ[k] k)) P.obj x) hx
  rw [← (e.restrictScalars k).finrank_eq,
    (WithConv.linearEquiv k (A →ₗ[k] k)).finrank_eq, Subspace.dual_finrank_eq]

include hx hy

/-- The tensor of the chosen vectors is a regular generator. -/
theorem tensor [FiniteDimensional k A] [FiniteDimensional k B] :
    IsRegularGenerator (P := exterior P Q) ((exteriorEquiv P Q).symm (x ⊗ₜ[k] y)) := by
  let R := WithConv ((A ⊗[k] B) →ₗ[k] k)
  let z := (exteriorEquiv P Q).symm (x ⊗ₜ[k] y)
  let f := (LinearMap.toSpanSingleton R (exterior P Q).obj z).restrictScalars k
  let e := WithConv.linearEquiv k ((A ⊗[k] B) →ₗ[k] k)
  have : FiniteDimensional k R := FiniteDimensional.of_injective e.toLinearMap e.injective
  have dim : Module.finrank k R = Module.finrank k (exterior P Q).obj := by
    rw [e.finrank_eq, Subspace.dual_finrank_eq, (exteriorEquiv P Q).finrank_eq,
      Module.finrank_tensorProduct, Module.finrank_tensorProduct, hx.finrank, hy.finrank]
  suffices surj : Function.Surjective f from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj, surj⟩
  intro t
  obtain ⟨w,rfl⟩ := (exteriorEquiv P Q).symm.surjective t
  induction w with
  | tmul v u =>
    obtain ⟨a,rfl⟩ := hx.surjective v
    obtain ⟨b,rfl⟩ := hy.surjective u
    refine ⟨toConv (FiniteDual.pair a.ofConv b.ofConv), (exteriorEquiv P Q).injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact exterior_smul x y a b
  | add w t hw ht =>
    obtain ⟨a,ha⟩ := hw
    obtain ⟨b,hb⟩ := ht
    exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩

/-- The Hom formula out of the two generators, before using the
universal property of the exterior product. -/
theorem mapTensor_bijective [FiniteDimensional k A] [FiniteDimensional k B]
    (X : FiniteRightComodule k A) (Y : FiniteRightComodule k B) :
    Function.Bijective ((exteriorBilinear k A B).mapTensor P X Q Y) := by
  let e := TensorProduct.congr (hx.evalEquiv X) (hy.evalEquiv Y)
  let f := ((hx.tensor hy).evalEquiv (exterior X Y)).trans (exteriorEquiv X Y)
  have eq : f.toLinearMap.comp ((exteriorBilinear k A B).mapTensor P X Q Y) =
      e.toLinearMap := by
    refine TensorProduct.ext' fun a b => ?_
    rw [LinearMap.comp_apply]
    refine (congrArg f ((exteriorBilinear k A B).mapTensor_tmul a b)).trans ?_
    change exteriorEquiv X Y (linear (exteriorHom a b)
      ((exteriorEquiv P Q).symm (x ⊗ₜ[k] y))) = (linear a x) ⊗ₜ[k] (linear b y)
    rw [exteriorEquiv_naturality, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  have bij : Function.Bijective (f.toLinearMap.comp
      ((exteriorBilinear k A B).mapTensor P X Q Y)) := eq.symm ▸ e.bijective
  exact ⟨fun _ _ h => bij.injective (congrArg f h),
    fun t => by
      obtain ⟨s,hs⟩ := bij.surjective (f t)
      exact ⟨s, f.injective hs⟩⟩

end IsRegularGenerator
end CatLib.FiniteRightComodule
