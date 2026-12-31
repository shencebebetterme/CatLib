/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:20:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RationalLineDegree
public import CatLib.FusionCategory.Frobenius.CyclicFrobeniusExtension

/-! # Arithmetic extension on the marked line with both Frobenius values -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


open Weights Module
variable {A : Type} [Field A] [Finite A] {P : ProfiniteGrp.{0}} {π : Γ k x →* P}
    {F : P →* P} {f : P}

namespace Rational

theorem disconnected (A : Type) [Field A] : TotallyDisconnectedSpace (absolute A) := by
  apply (totallyDisconnectedSpace_iff _).mpr
  intro S _ h g hg t ht
  exact AlgEquiv.ext fun z =>
    (Affine.generic_locally_constant (K := K A) z).apply_eq_of_isPreconnected h hg ht

theorem lifted {β : RingAut (Ω A)} (b : β (Rational.coord A) = Rational.coord A)
    (pow : ∀ d, β (algebraMap (const A) (Ω A) d) =
      algebraMap (const A) _ (d ^ Nat.card A)) :
    ∃ a : absolute A, a.toRingEquiv = β ∧ ∀ c : const A, a c.val = c.val ^ Nat.card A := by
  have eq (d : const A) : β d.val = d.val ^ Nat.card A := (pow d).trans (map_pow _ _ _)
  refine ⟨abs β b (fun d => ?_),rfl,eq⟩
  have n : algebraMap A (Ω A) d ∈ const A := (const A).algebraMap_mem d
  have t := eq ⟨_,n⟩
  change β (algebraMap A (Ω A) d) = (algebraMap A (Ω A) d) ^ _ at t
  let _ := Fintype.ofFinite A
  rw [t,← map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card]

end Rational

namespace Realization
open Rational

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ P V} {u : (Module.End ℂ V)ˣ} {v : V}

/-- With a cyclic vector, the geometric representation becomes an arithmetic
representation even when the intertwiner has arbitrary determinant. -/
theorem arithmetic (r : Realization π (Rational.const A) (Rational.coord A) (Nat.card A) F f)
    (c : PlaceContinuous κ.toRingHom ρ) (s : Spanning ρ v) (b : u.val v = v)
    (i : ∀ g, u.val * ρ g = ρ (F g) * u.val) :
    ∃ (a h : absolute A) (τ : Representation ℂ (absolute A) V),
      PointLift (Rational.const A) (Rational.coord A) (Nat.card A) a.toRingEquiv ∧
      PointLift (Rational.const A) (1-Rational.coord A) (Nat.card A) h.toRingEquiv ∧
      PlaceContinuous κ.toRingHom τ ∧ τ a = u.val ∧ τ h = ρ f * u.val ∧
      ∀ g, τ (includeGeo A g) = ρ (r.η g) := by
  obtain ⟨d⟩ := degree A
  obtain ⟨a,e,w⟩ := Rational.lifted r.coord r.base
  have : CompactSpace (absolute A) := geometric_compact
  have := disconnected A
  obtain ⟨τ,t,m,g⟩ := extend_closed (ρ := pull ρ r.η) (closed_embedding A)
    d.kernel d.continuous (d.lift a w) (c.comp r.continuous)
    (Spanning.pull r.onto s) b (by
      intro y z yz
      have ht : z.toRingEquiv = r.β * y.toRingEquiv * r.β⁻¹ := by
        rw [← e]
        exact RingEquiv.ext fun v => DFunLike.congr_fun yz v
      exact (i _).trans (congrArg (fun a => ρ a * u.val) (r.acts y z ht).symm))
  refine ⟨a,includeGeo A r.γ * a,τ,by rw [e]; exact r.first,?_,t,m,?_,g⟩
  · change PointLift _ _ _ (r.γ.toRingEquiv * a.toRingEquiv)
    rw [e]
    exact r.second
  rw [map_mul,g,m]
  exact congrArg (fun a => ρ a * u.val) r.ratio

end Realization

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
