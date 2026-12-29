/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:23:03 +08:00
-/
module

public import CatLib.Modular.DeligneMatrices
public import CatLib.Modular.JointRealization
public import CatLib.FusionCategory.Deligne.Nondegenerate
public import CatLib.FusionCategory.MugerRank

/-! # Joint realization and factorization of product matrices

A pair of realized inputs gives the Kronecker product with the product
diagonal. Conversely a modular subcategory splits off both matrices
through one bijection with pairs of simple labels.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local instance] Abelian.hasFiniteBiproducts AdmitsFusion.ofExisting

namespace ModularDatum.JointRealizable
variable {I J L : Type*} {u : I} {v : J}
    {S : Matrix I I ℂ} {T : I → ℂ} {R : Matrix J J ℂ} {U : J → ℂ}

section
attribute [local instance] fusionProductCategory productBraiding

/-- A concrete simultaneous realization on the matrix Deligne product. -/
theorem prod (h : JointRealizable u S T) (g : JointRealizable v R U) :
    JointRealizable (u,v) (Matrix.of fun (i j : I × J) => S i.1 j.1 * R i.2 j.2)
      (fun i => T i.1 * U i.2) := by
  obtain ⟨C,c,b,r,e,hm,hu,hs,ht⟩ := h
  obtain ⟨D,d,a,s,f,hn,hv,hr,hU⟩ := g
  let := BraidedFusionCategory.ofExisting ℂ (FusionProduct ℂ C D)
  let P := isDeligneProduct_purePairs ℂ C D
  have bra := isProdBraided_purePairs ℂ C D
  have tw : TensorCategory.IsProdTwist (purePairs ℂ C D) r.θ s.θ (productRibbon ℂ r s).θ :=
    productRibbon_pair ℂ r s
  have mod := (productRibbon ℂ r s).isModular_of_isMugerNondegenerate ℂ
    (fusionProduct_nondegenerate ℂ C D
      (r.isMugerNondegenerate_of_isModular ℂ hm) (s.isMugerNondegenerate_of_isModular ℂ hn))
  refine ⟨FusionProduct ℂ C D, inferInstance, inferInstance, productRibbon ℂ r s,
    (e.prodCongr f).trans P.simpleEquiv, mod, ?_, ?_, ?_⟩
  · change P.simpleEquiv (e u,f v) = _
    rw [hu,hv,P.simpleEquiv_unit]
  · rintro ⟨i,j⟩ ⟨l,m⟩
    exact (P.sMatrix_simpleEquiv bra tw (e i) (e l) (f j) (f m)).trans
      (congrArg₂ (· * ·) (hs i l) (hr j m))
  · rintro ⟨i,j⟩
    exact (P.twistScalar_simpleEquiv tw (e i) (f j)).trans
      ((congrArg₂ (· * ·) (ht i) (hU j)).trans (mul_inv _ _).symm)

end

theorem of_product {A : Matrix L L ℂ} {B : L → ℂ}
    (h : JointRealizable u S T) (g : JointRealizable v R U) (e : I × J ≃ L)
    (hA : ∀ i j, A (e i) (e j) = S i.1 j.1 * R i.2 j.2)
    (hB : ∀ i, B (e i) = T i.1 * U i.2) :
    JointRealizable (e (u,v)) A B := by
  rw [← reindex_iff e, Equiv.symm_apply_apply]
  rw [show A.submatrix e e = Matrix.of (fun i j => S i.1 j.1 * R i.2 j.2) from Matrix.ext hA,
    show B ∘ e = (fun i => T i.1 * U i.2) from funext hB]
  exact h.prod g

end ModularDatum.JointRealizable

namespace ClosedSimpleClasses
attribute [local instance] fusionCategory

variable {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (P : ClosedSimpleClasses ℂ C)

open ModularDatum

/-- The modular subcategory and its centralizer give realized matrix
factors, on any vacuum-preserving numberings of their simple classes. -/
theorem factor_matrices {I J L : Type*} {u : I} {v : J} {w : L}
    {S : Matrix L L ℂ} {T : L → ℂ}
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (l : L ≃ SimpleClass C)
    (hw : l w = fusionUnitClass ℂ)
    (hs : ∀ i j, r.sMatrix ℂ (l i) (l j) = S i j)
    (ht : ∀ i, twistScalar ℂ r (l i) = (T i)⁻¹)
    (hP : (r.pullback P.property.ι).IsModular ℂ)
    (e : I ≃ SimpleClass P.Category) (f : J ≃ SimpleClass P.centralizer.Category)
    (hu : e u = fusionUnitClass ℂ) (hv : f v = fusionUnitClass ℂ) :
    ∃ (p : I × J ≃ L) (A : Matrix I I ℂ) (a : I → ℂ) (B : Matrix J J ℂ) (b : J → ℂ),
      p (u,v) = w ∧ JointRealizable u A a ∧ JointRealizable v B b ∧
      (∀ i j, S (p i) (p j) = A i.1 j.1 * B i.2 j.2) ∧
      ∀ i, T (p i) = a i.1 * b i.2 := by
  let := BraidedFusionCategory.ofExisting ℂ P.Category
  let := BraidedFusionCategory.ofExisting ℂ P.centralizer.Category
  have hQ := P.modular_centralizer r hm hP
  let Q := P.isDeligneProduct_multiplication_of_modular r (by rwa [restrictRibbon_eq_pullback])
  let g := (e.prodCongr f).trans Q.simpleEquiv
  let p := g.trans l.symm
  let R := r.pullback P.property.ι
  let R' := r.pullback P.centralizer.property.ι
  have tw : TensorCategory.IsProdTwist P.multiplication R.θ R'.θ r.θ :=
    fun X Y => (P.multiplication_twist r X Y).symm
  refine ⟨p,(R.sMatrix ℂ).submatrix e e,fun i => (twistScalar ℂ R (e i))⁻¹,
    (R'.sMatrix ℂ).submatrix f f,fun i => (twistScalar ℂ R' (f i))⁻¹,?_,
    ⟨P.Category,inferInstance,inferInstance,R,e,hP,hu,fun _ _ => rfl,fun i => (inv_inv _).symm⟩,
    ⟨P.centralizer.Category,inferInstance,inferInstance,R',f,hQ,hv,fun _ _ => rfl,
      fun i => (inv_inv _).symm⟩,?_,?_⟩
  · apply l.symm_apply_eq.mpr
    change Q.simpleEquiv (e u,f v) = l w
    rw [hu,hv,hw,Q.simpleEquiv_unit]
  · rintro ⟨i,j⟩ ⟨m,n⟩
    rw [← hs]
    simp only [p,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact Q.sMatrix_simpleEquiv P.isProdBraided_multiplication tw
      (e i) (e m) (f j) (f n)
  · rintro ⟨i,j⟩
    apply inv_injective
    rw [← ht,mul_inv,inv_inv,inv_inv]
    simp only [p,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact Q.twistScalar_simpleEquiv tw (e i) (f j)

end ClosedSimpleClasses
end CatLib
