/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:23:14 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Spherical

/-! # Copairings under transport up to a scalar

A change of face labels can preserve the trace pairing only up to a
nonzero factor. Transport of the canonical tensor and of the trace-dual
basis then contributes this same factor. For a whole triangulation,
the factors multiply over the tetrahedra.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open scoped TensorProduct
open PiTensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k]

section
variable {U V U' V' : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup U'] [AddCommGroup V'] [Module k U] [Module k V] [Module k U'] [Module k V']
    (p : V →ₗ[k] U →ₗ[k] k) (q : V' →ₗ[k] U' →ₗ[k] k) [p.IsPerfPair] [q.IsPerfPair]
    (f : U ≃ₗ[k] U') (g : V ≃ₗ[k] V')

/-- Transport a vector representing a coordinate functional. -/
theorem dualBasis_congr_scale (a : kˣ) (h : ∀ u v, q (g v) (f u) = (a : k) * p v u)
    {ι : Type*} (b : Module.Basis ι k U) (i : ι) :
    g (p.toPerfPair.symm (b.coord i)) = (a : k) • q.toPerfPair.symm ((b.map f).coord i) := by
  apply q.toPerfPair.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  ext x
  obtain ⟨u, rfl⟩ := f.surjective x
  refine (h u _).trans ?_
  rw [LinearMap.apply_symm_toPerfPair_self]
  simp [Module.Basis.coord_apply]

variable [FiniteDimensional k U] [FiniteDimensional k U']

theorem resolve_congr_scale (a : k) (h : ∀ u v, q (g v) (f u) = a * p v u)
    (z : U ⊗[k] V) (u : U) :
    resolve q (TensorProduct.map f.toLinearMap g.toLinearMap z) (f u) = a • f (resolve p z u) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy, smul_add]
  | tmul x y => simp [h, mul_smul]

/-- The positive and negative legs of a canonical cup need not be changed
by strict isometries. -/
theorem cup_congr_scale (a : kˣ) (h : ∀ u v, q (g v) (f u) = (a : k) * p v u) :
    TensorProduct.map f.toLinearMap g.toLinearMap (cup p) = (a : k) • cup q := by
  apply (resolve q).injective
  ext x
  obtain ⟨u, rfl⟩ := f.surjective x
  rw [resolve_congr_scale p q f g a h, map_smul, resolve_cup, resolve_cup]
  rfl

end

section
variable {ι : Type*} [Fintype ι] {U V U' V' : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
    [∀ i, AddCommGroup (U' i)] [∀ i, AddCommGroup (V' i)]
    [∀ i, Module k (U i)] [∀ i, Module k (V i)]
    [∀ i, Module k (U' i)] [∀ i, Module k (V' i)]
    [∀ i, FiniteDimensional k (U i)] [∀ i, FiniteDimensional k (U' i)]
    (p : ∀ i, V i →ₗ[k] U i →ₗ[k] k) (q : ∀ i, V' i →ₗ[k] U' i →ₗ[k] k)
    [∀ i, (p i).IsPerfPair] [∀ i, (q i).IsPerfPair]
    (f : ∀ i, U i ≃ₗ[k] U' i) (g : ∀ i, V i ≃ₗ[k] V' i)
    (a : ι → kˣ) (h : ∀ i u v, q i (g i v) (f i u) = (a i : k) * p i v u)

include h in
/-- The scaling of the total pairing can be tested on pure tensors in both variables. -/
theorem productDual_congr_scale (u : ⨂[k] i, U i) (v : ⨂[k] i, V i) :
    productDual q (PiTensorProduct.congr g v) (PiTensorProduct.congr f u) =
      (∏ i, (a i : k)) * productDual p v u := by
  induction v using PiTensorProduct.induction_on with
  | add x y hx hy => simp [hx, hy, mul_add]
  | smul_tprod r y =>
    induction u using PiTensorProduct.induction_on with
    | add x z hx hz => simp only [map_add, mul_add, hx, hz]
    | smul_tprod s x =>
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, congr_tprod, productDual_apply,
        h, Finset.prod_mul_distrib]
      ac_rfl

include h in
/-- Transport of the full canonical state contributes one scalar per tetrahedron. -/
theorem productCup_congr_scale :
    TensorProduct.map (PiTensorProduct.congr f).toLinearMap (PiTensorProduct.congr g).toLinearMap
      (productCup p) = (∏ i, (a i : k)) • productCup q := by
  have e : ((∏ i, a i : kˣ) : k) = ∏ i, (a i : k) := map_prod (Units.coeHom k) a _
  rw [← e]
  refine cup_congr_scale (productDual p).toLinearMap (productDual q).toLinearMap
    (PiTensorProduct.congr f) (PiTensorProduct.congr g) _ ?_
  intro u v
  rw [e]
  exact productDual_congr_scale p q f g a h u v

end
open CategoryTheory Bicategory Gray
universe w v u t
section
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    {k : Type t} [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (lin : TensorLinear k G)

/-- A trace transformation law on composites of opposite coupons determines
the transformation of the tetrahedral copairing as a map from the field. -/
theorem Tetra.copairing_congr_scale (r s : Tetra G)
    (f : r.Pos ≃ₗ[k] s.Pos) (g : r.Neg ≃ₗ[k] s.Neg) (a : kˣ)
    (h : ∀ u v, (S.trace k lin s.input s.e03).tr s.left (f u ≫ g v) =
      (a : k) * (S.trace k lin r.input r.e03).tr r.left (u ≫ v)) :
    TensorProduct.map f.toLinearMap g.toLinearMap ∘ₗ r.copairing S.planar lin (bends S) =
      (a : k) • s.copairing S.planar lin (bends S) := by
  let := r.finite k
  let := s.finite k
  let := r.perfect S.planar lin (bends S)
  let := s.perfect S.planar lin (bends S)
  have e := cup_congr_scale
    ((surface S.planar lin (bends S) r.input r.e03).contraction r.left r.right)
    ((surface S.planar lin (bends S) s.input s.e03).contraction s.left s.right) f g a
    (fun u v => by rw [CyclicTrace.contraction_apply, CyclicTrace.contraction_apply]; exact h u v)
  apply LinearMap.ext
  intro z
  simp only [copairing, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, map_smul, e,
    LinearMap.smul_apply]
  exact smul_comm _ _ _

/-- The full associated state transforms by the product of the changes
of the surface trace on the individual tetrahedra. -/
theorem Network.frontState_congr_scale {ι σ σ' : Type*} [Fintype ι]
    (N : Network G ι σ) (N' : Network G ι σ')
    (f : ∀ i, (N.tetra i).Pos ≃ₗ[k] (N'.tetra i).Pos)
    (g : ∀ i, (N.tetra i).Neg ≃ₗ[k] (N'.tetra i).Neg) (a : ι → kˣ)
    (h : ∀ i u v, N'.pairing (S.trace k lin) i (g i v) (f i u) =
      (a i : k) * N.pairing (S.trace k lin) i v u) :
    TensorProduct.map (PiTensorProduct.congr f).toLinearMap (PiTensorProduct.congr g).toLinearMap
      (N.frontState S.planar lin (bends S)) =
      (∏ i, (a i : k)) • N'.frontState S.planar lin (bends S) := by
  let _ : ∀ i, FiniteDimensional k (N.tetra i).Pos := fun i => (N.tetra i).finite k
  let _ : ∀ i, FiniteDimensional k (N'.tetra i).Pos := fun i => (N'.tetra i).finite k
  exact productCup_congr_scale (N.pairing (surface S.planar lin (bends S)))
    (N'.pairing (surface S.planar lin (bends S))) f g a h

end
end CatLib.TwoCategory.StateSum.TenJ
