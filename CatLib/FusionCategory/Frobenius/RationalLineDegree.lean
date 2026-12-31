/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:17:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedConstantField
public import CatLib.FusionCategory.Frobenius.FiniteFieldDegree

/-! # The arithmetic degree on the marked special line -/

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


open External.Companion.Affine

namespace Rational

variable [Finite k]

theorem degree_of_embedding {F : Type} [Field F] [Algebra k F] [Algebra F N]
    [Algebra.IsAlgebraic F N] [IsScalarTower k F N] (i : AlgebraicClosure k →ₐ[k] N) :
    ∃ d : Gal(N/F) →* ProInt, Continuous d ∧
      ∀ g x, i (profinitePower k (d g) x) = g (i x) := by
  let _ := i.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) N :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let r : Gal(N/F) →* Absolute k := (AlgEquiv.restrictNormalHom (AlgebraicClosure k)).comp
    (AlgEquiv.restrictScalarsHom k)
  have e (g : Gal(N/F)) (x : AlgebraicClosure k) : i (r g x) = g (i x) :=
    (g.restrictScalars k).restrictNormal_commutes _ _
  have c : Continuous r := by
    apply krull_continuous
    intro x
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (generic_locally_constant (K := F) (i x)) g] with h a
    exact i.injective ((e _ _).trans (a.trans (e _ _).symm))
  exact ⟨(profinitePower k).symm.toMonoidHom.comp r,(profinitePower k).symm.continuous.comp c,
    fun g x => by
      change i (profinitePower k ((profinitePower k).symm (r g)) x) = _
      rw [ContinuousMulEquiv.apply_symm_apply,e]⟩

structure Degree (k : Type) [Field k] [Finite k] where
  d : absolute k →* ProInt
  continuous : Continuous d
  kernel : d.ker = (includeGeo k).range
  lift : ∀ g, (∀ c : const k, g c.val = c.val ^ Nat.card k) →
    d g = External.Companion.frobenius

theorem degree (k : Type) [Field k] [Finite k] : Nonempty (Degree k) := by
  have : IsAlgClosure k (const k) := algebraicClosure.isAlgClosure k _
  let u := IsAlgClosure.equiv k (AlgebraicClosure k) (const k)
  let i := (const k).val.comp u.toAlgHom
  obtain ⟨d,c,e⟩ := degree_of_embedding (F := K k) i
  refine ⟨d,c,?_,?_⟩
  · ext g
    rw [MonoidHom.mem_ker,image]
    constructor
    · intro h z
      obtain ⟨x,rfl⟩ := u.surjective z
      change g (i x) = i x
      rw [← e,h,map_one,AlgEquiv.one_apply]
    intro h
    apply (profinitePower k).injective
    apply AlgEquiv.ext
    intro x
    apply (show Injective i from i.injective)
    rw [e,map_one,AlgEquiv.one_apply]
    exact h (u x)
  intro g h
  apply (profinitePower k).injective
  apply AlgEquiv.ext
  intro x
  apply (show Injective i from i.injective)
  have a : profinitePower k External.Companion.frobenius x = x ^ Nat.card k := by
    simpa only [pow_one] using (profinitePower_at (k := k) 1 x)
  rw [e,a,map_pow]
  exact h (u x)

end Rational

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
