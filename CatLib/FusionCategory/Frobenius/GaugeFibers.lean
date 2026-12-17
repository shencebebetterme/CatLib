/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:14:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GaugeData

/-! # Finite choices over a fusion point

A finite orbit under the stabilizer of the associator suffices to
control every fiber of the joint orbit. Two joint orbits related by
specialization then agree as soon as their associators are equivalent.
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

def choices (P : N.Recoupling k) (x : σ → k) : Set (σ → k) :=
  {z | ∃ u : N.VertexGauge k, u • P = P ∧ d.act u x = z}

def FiniteChoices (P : N.Recoupling k) (x : σ → k) := (d.choices P x).Finite

theorem finite_fibers (P : N.Recoupling k) (x : σ → k) (h : d.FiniteChoices P x)
    (p : N.AssociatorAlgebra k →ₐ[k] k) :
    {z | ∃ y : N.GaugeAlgebra k →ₐ[k] k, (y.comp (d.joint P x)).comp
      (IsScalarTower.toAlgHom k (N.AssociatorAlgebra k) (Poly N σ k)) = p ∧
        y.comp (d.joint P x) = z}.Finite := by
  by_cases hp : ∃ u : N.VertexGauge k, (u • P).specialize k = p
  · obtain ⟨u,rfl⟩ := hp
    apply (Set.Finite.image (fun z => point k (u • P) (d.act u z)) h).subset
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨v,rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective y
    change ((gaugeSpecialize k v).comp (d.joint P x)).comp _ = _ at hy
    change (gaugeSpecialize k v).comp (d.joint P x) ∈ _
    rw [joint_eval_self] at hy ⊢
    rw [point, aevalTower_comp_toAlgHom] at hy
    have he : v • P = u • P := (N.associatorAlgebraEquiv k k).symm.injective hy
    refine ⟨d.act (u⁻¹*v) x, ⟨u⁻¹*v, by rw [mul_smul, he, inv_smul_smul],rfl⟩, ?_⟩
    dsimp only
    rw [← d.mul, mul_inv_cancel_left, he]
  · apply Set.finite_empty.subset
    rintro _ ⟨y,hy,_⟩
    obtain ⟨v,rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective y
    change ((gaugeSpecialize k v).comp (d.joint P x)).comp _ = _ at hy
    rw [joint_eval_self,point,aevalTower_comp_toAlgHom] at hy
    exact (hp ⟨v,hy⟩).elim

variable [IsAlgClosed k]

theorem orbit_ker_le (P : N.Recoupling k) (u : N.VertexGauge k) :
    RingHom.ker P.orbitMap ≤ RingHom.ker (u • P).orbitMap := by
  have := N.gaugeAlgebra_isDomain k
  intro a ha
  change P.orbitMap a = 0 at ha
  change (u • P).orbitMap a = 0
  by_contra ne
  obtain ⟨p,hp⟩ := Affine.exists_point_ne_zero k _ ne
  obtain ⟨v,rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective p
  apply hp
  change ((gaugeSpecialize k v).comp (u • P).orbitMap) a = 0
  rw [Recoupling.specialize_comp_orbitMap]
  change (v • u • P).specialize k a = 0
  rw [← mul_smul]
  have he := P.specialize_comp_orbitMap (v*u)
  change (gaugeSpecialize k (v*u)).comp P.orbitMap = ((v*u) • P).specialize k at he
  rw [← he, AlgHom.comp_apply, ha, map_zero]

theorem common_point_aux {A B : Type} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [IsDomain B]
    (f g : MvPolynomial σ A →ₐ[k] B)
    (h : ∀ p : A →ₐ[k] k,
      {u | ∃ y : B →ₐ[k] k, (y.comp f).comp (IsScalarTower.toAlgHom k A (MvPolynomial σ A)) = p ∧ y.comp f = u}.Finite)
    (hk : ∀ a, f a = 0 → g a = 0)
    (hb : ∀ a, f (C a) = 0 ↔ g (C a) = 0) :
    ∃ x y : B →ₐ[k] k, x.comp f = y.comp g :=
  common_point_of_finite_fibers (IsScalarTower.toAlgHom k A (MvPolynomial σ A)) f g h
    (fun {_} => hk _) (Ideal.ext hb)

theorem same_orbit (P Q : N.Recoupling k) (x y : σ → k) (h : d.FiniteChoices P x)
    (hb : Q ∈ MulAction.orbit (N.VertexGauge k) P)
    (hk : RingHom.ker (d.joint P x) ≤ RingHom.ker (d.joint Q y)) :
    ∃ u : N.VertexGauge k, u • P = Q ∧ d.act u x = y := by
  have := N.gaugeAlgebra_isDomain k
  have he : RingHom.ker P.orbitMap = RingHom.ker Q.orbitMap := by
    obtain ⟨w,rfl⟩ := hb
    exact le_antisymm (orbit_ker_le P w) (by
      simpa only [inv_smul_smul] using orbit_ker_le (w • P) w⁻¹)
  have hr : ∃ s t : N.GaugeAlgebra k →ₐ[k] k,
      s.comp (d.joint P x) = t.comp (d.joint Q y) := by
    refine common_point_aux (k := k) (A := N.AssociatorAlgebra k) (B := N.GaugeAlgebra k)
      (σ := σ)
      (d.joint P x) (d.joint Q y) (d.finite_fibers P x h) (fun _ h₁ => hk h₁) ?_
    intro a
    rw [joint, joint, aevalTower_C, aevalTower_C]
    exact SetLike.ext_iff.mp he a
  obtain ⟨s,t,ht⟩ := hr
  obtain ⟨u,rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective s
  obtain ⟨v,rfl⟩ := (N.gaugeAlgebraEquiv k k).symm.surjective t
  change (gaugeSpecialize k u).comp (d.joint P x) =
    (gaugeSpecialize k v).comp (d.joint Q y) at ht
  rw [joint_eval_self, joint_eval_self] at ht
  obtain ⟨h₁,h₂⟩ := point_injective ht
  exact ⟨v⁻¹*u, by rw [mul_smul,h₁,inv_smul_smul],
    by rw [d.mul,h₂,← d.mul,inv_mul_cancel,d.one]⟩

end CatLib.Frobenius.GaugeData
