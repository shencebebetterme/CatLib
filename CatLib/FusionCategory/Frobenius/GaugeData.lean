/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:11:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteFiberAlgebraic
public import CatLib.FusionCategory.Frobenius.GaugeSpecialization
public import CatLib.AlgebraicGeometry.DenseSpecialization

/-! # A gauge action with additional coordinates

Adjoin a family of polynomial coordinates to the associator algebra.
The group law and compatibility with base change suffice to describe
the joint orbit by a single algebra homomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open FusionMultiplicity FusionMultiplicity.Rules MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {σ : Type}

structure GaugeData (N : Rules I M) (σ : Type) where
  act : ∀ {R : Type} [CommRing R], N.VertexGauge R → (σ → R) → σ → R
  one : ∀ {R : Type} [CommRing R] (x : σ → R), act 1 x = x
  mul : ∀ {R : Type} [CommRing R] (u v : N.VertexGauge R) (x : σ → R),
    act (u*v) x = act u (act v x)
  map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : N.VertexGauge R) (x : σ → R), f ∘ act u x = act (mapGauge f u) (f ∘ x)

namespace GaugeData

variable (d : GaugeData N σ) {k : Type} [Field k]
    {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

abbrev Poly (N : Rules I M) (σ k : Type) [Field k] := MvPolynomial σ (N.AssociatorAlgebra k)

def point (k : Type) [Field k] [Algebra k R] (P : N.Recoupling R) (x : σ → R) :
    Poly N σ k →ₐ[k] R := aevalTower (P.specialize k) x

theorem point_map (P : N.Recoupling R) (x : σ → R) (f : R →ₐ[k] S) :
    f.comp (point k P x) = point k (P.map f.toRingHom) (f ∘ x) := by
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro a
    change f (aevalTower (P.specialize k) x (C a)) = aevalTower _ _ (C a)
    rw [aevalTower_C, aevalTower_C, ← specialize_map]
    rfl
  · intro i
    change f (aevalTower (P.specialize k) x (X i)) = aevalTower _ _ (X i)
    rw [aevalTower_X, aevalTower_X]
    rfl

theorem point_injective {P Q : N.Recoupling R} {x y : σ → R} (h : point k P x = point k Q y) :
    P = Q ∧ x = y := by
  constructor
  · apply (N.associatorAlgebraEquiv k R).symm.injective
    apply AlgHom.ext
    intro a
    change P.specialize k a = Q.specialize k a
    simpa only [point, aevalTower_C] using DFunLike.congr_fun h (C a)
  · funext i
    simpa only [point, aevalTower_X] using DFunLike.congr_fun h (X i)

def joint (P : N.Recoupling k) (x : σ → k) :
    Poly N σ k →ₐ[k] N.GaugeAlgebra k :=
  aevalTower P.orbitMap (d.act (N.universalGauge k) (algebraMap k _ ∘ x))

theorem joint_eval (P : N.Recoupling k) (x : σ → k) (u : N.VertexGauge R) :
    (gaugeSpecialize k u).comp (d.joint P x) =
      point k (u • P.map (algebraMap k R)) (d.act u (algebraMap k R ∘ x)) := by
  have he : mapGauge (gaugeSpecialize k u).toRingHom (N.universalGauge k) = u :=
    (N.gaugeAlgebraEquiv k R).apply_symm_apply u
  let f := gaugeSpecialize k u
  have h : f ∘ (algebraMap k (N.GaugeAlgebra k) ∘ x) = algebraMap k R ∘ x :=
    funext fun i => f.commutes (x i)
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply,
      joint, point, aevalTower_C, ← Recoupling.specialize_comp_orbitMap]
  · intro i
    have hx := d.map f.toRingHom (N.universalGauge k) (algebraMap k _ ∘ x)
    change f ∘ d.act _ _ = d.act (mapGauge (gaugeSpecialize k u).toRingHom _) (f ∘ _) at hx
    rw [he,h] at hx
    change f (aevalTower P.orbitMap _ (X i)) = aevalTower _ _ (X i)
    rw [aevalTower_X, aevalTower_X]
    exact congrFun hx i

theorem joint_eval_self (P : N.Recoupling k) (x : σ → k) (u : N.VertexGauge k) :
    (gaugeSpecialize k u).comp (d.joint P x) = point k (u • P) (d.act u x) :=
  d.joint_eval P x u

end GaugeData
end CatLib.Frobenius
