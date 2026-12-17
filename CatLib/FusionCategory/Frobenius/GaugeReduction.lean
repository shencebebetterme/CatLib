/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:18:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaugeAscent

/-! # Simultaneous reduction of a fusion point and auxiliary coordinates

Over a split subring, translate the special point by each rational
gauge and lift the translation to the generic fiber. This transfers
all joint orbit equations to the special fiber. The coefficient
section supplies the splitting for valuation rings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.GaugeData
open FusionMultiplicity FusionMultiplicity.Rules MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {σ : Type} (d : GaugeData N σ) {k : Type} [Field k]

variable {R L : Type} [CommRing R] [Field L]

theorem point_smul_map [Algebra k R] [Algebra k L] (f : R →ₐ[k] L)
    (A : N.Recoupling R) (y : σ → R) (w : N.VertexGauge R) :
    f.comp (point k (w • A) (d.act w y)) =
      point k (mapGauge f.toRingHom w • A.map f.toRingHom)
        (d.act (mapGauge f.toRingHom w) (f ∘ y)) := by
  rw [point_map, Recoupling.map_smul]
  exact congrArg (point k _) (d.map f.toRingHom w y)

variable [IsAlgClosed k]

theorem joint_kernel [Algebra k R] [Algebra k L]
    (f : R →ₐ[k] L) (hf : Function.Injective f) (g : R →ₐ[k] k)
    (P : N.Recoupling k) (A : N.Recoupling R) (x : σ → k) (y : σ → R)
    (u : N.VertexGauge L) (hu : u • P.map (algebraMap k L) = A.map f.toRingHom)
    (hx : d.act u (algebraMap k L ∘ x) = f ∘ y) :
    RingHom.ker (d.joint P x) ≤ RingHom.ker (d.joint (A.map g.toRingHom) (g ∘ y)) := by
  have := N.gaugeAlgebra_isDomain k
  intro a ha
  change d.joint P x a = 0 at ha
  change d.joint (A.map g.toRingHom) (g ∘ y) a = 0
  by_contra ne
  obtain ⟨p,hp⟩ := Affine.exists_point_ne_zero k _ ne
  obtain ⟨v,rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective p
  let w := mapGauge (algebraMap k R) v
  have hv : mapGauge g.toRingHom w = v := by
    funext t
    exact Units.ext (Matrix.ext fun i j => g.commutes ((v t).val i j))
  have hz : point k (w • A) (d.act w y) a = 0 := by
    apply hf
    rw [map_zero, ← AlgHom.comp_apply, d.point_smul_map, ← hu, ← hx, ← mul_smul, ← d.mul,
      ← joint_eval, AlgHom.comp_apply, ha, map_zero]
  apply hp
  change ((gaugeSpecialize k v).comp (d.joint (A.map g.toRingHom) (g ∘ y))) a = 0
  rw [joint_eval_self, ← hv, ← d.point_smul_map, AlgHom.comp_apply, hz, map_zero]

variable [CharZero k] [IsAlgClosed L]

theorem fusion_reduction [Algebra k R] [Algebra k L]
    (f : R →ₐ[k] L) (hf : Function.Injective f) (g : R →ₐ[k] k)
    (P : N.RigidForm k) (A : N.Recoupling R) (x : σ → k) (y : σ → R)
    (h : d.FiniteChoices P.data x) (u : N.VertexGauge L)
    (hu : u • P.data.map (algebraMap k L) = A.map f.toRingHom)
    (hx : d.act u (algebraMap k L ∘ x) = f ∘ y) :
    ∃ v : N.VertexGauge k, v • P.data = A.map g.toRingHom ∧ d.act v x = g ∘ y :=
  d.same_orbit _ _ _ _ h (fusion_specialization f hf g P A ⟨u,hu⟩)
    (d.joint_kernel f hf g _ _ _ _ u hu hx)

open IsLocalRing

theorem valuation_reduction (V : ValuationSubring L) (a : k →+* V)
    (P : N.RigidForm k) (A : N.Recoupling V) (x : σ → k) (y : σ → V)
    (h : d.FiniteChoices P.data x) (u : N.VertexGauge L)
    (hu : u • P.data.map (V.subtype.comp a) = A.map V.subtype)
    (hx : d.act u ((V.subtype.comp a) ∘ x) = V.subtype ∘ y) :
    ∃ v : N.VertexGauge (ResidueField V),
      v • P.data.map ((residue V).comp a) = A.map (residue V) ∧
        d.act v (((residue V).comp a) ∘ x) = residue V ∘ y := by
  obtain ⟨s,hs,ha⟩ := ValuedDescent.coefficient_section V a
  let : IsAlgClosed (ResidueField V) := ValuedDescent.closed_residue V
  let : CharZero (ResidueField V) := by
    constructor
    intro m n he
    apply Nat.cast_injective (R := k)
    apply ((residue V).comp a).injective
    rw [map_natCast, map_natCast, he]
  let : Algebra (ResidueField V) V := s.toAlgebra
  let : Algebra (ResidueField V) L := (V.subtype.comp s).toAlgebra
  let f : V →ₐ[ResidueField V] L := ⟨V.subtype, fun _ => rfl⟩
  let g : V →ₐ[ResidueField V] ResidueField V :=
    ⟨residue V, fun x => DFunLike.congr_fun hs x⟩
  let b := (residue V).comp a
  have eq : (algebraMap (ResidueField V) L).comp b = V.subtype.comp a :=
    RingHom.ext fun t => congrArg V.subtype (ha t)
  refine d.fusion_reduction f (fun _ _ he => Subtype.ext he) g (P.map b) A
    (b ∘ x) y (d.finiteChoices_map _ _ h b) u ?_ ?_
  · change u • P.data.map ((algebraMap (ResidueField V) L).comp b) = _
    rw [eq]
    exact hu
  · change d.act u (((algebraMap (ResidueField V) L).comp b) ∘ x) = _
    rw [eq]
    exact hx

end CatLib.Frobenius.GaugeData
