/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:40:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberSequence

/-! # Equivariance of inflation and restriction

The maps on the geometric cohomology groups intertwine Frobenius on
the total space with Frobenius on the two terms from the base.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

namespace FiberGroup

variable [CompactSpace M] [T2Space B] [IsTopologicalGroup B]
variable {α : Representation ℂ B V} (T : FiberGroup i q)
    {τ : Representation ℂ Q (pull α i).invariants} (e : τ = T.base α)

def fromQuotient : CoefficientMap q τ α where
  cont := T.quotient
  linear := (pull α i).invariants.subtype
  equivariant b v := by rw [e]; exact T.base_apply α b v

theorem fromQuotient_injective : Function.Injective ((T.fromQuotient e).first κ) := by
  subst τ
  exact T.inflate_injective α

theorem fromQuotient_exact (c : PlaceContinuous κ α) (x : adicH1 κ α) :
    T.restriction c x = 0 ↔ ∃ u, (T.fromQuotient e).first κ u = x := by
  subst τ
  exact T.exact_first c x

end FiberGroup

namespace FiberSequence

variable (S : FiberSequence j k i q p)
variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]
variable [T2Space B] [IsTopologicalGroup B]

local notation "β" => pull ρ (j.comp i)
local notation "α₀" => pull ρ j
variable (c : PlaceContinuous κ ρ)

omit [CompactSpace M] [T2Space A] [IsTopologicalGroup A] [T2Space B] [IsTopologicalGroup B] in
include S c in
theorem total_cont : PlaceContinuous κ α₀ := c.comp S.total.continuous

local notation "c₀" => S.total_cont c
local notation "L" => S.directZero ρ
local notation "R" => S.directOne c

def inflate (ρ : Representation ℂ A V) :=
  S.geom.fromQuotient (α := pull ρ j) (S.pull_zero ρ)

/-- Restriction takes values in local sections fixed by the base. -/
def restrictOne : adicH1 κ α₀ →ₗ[ℂ] (pull R k).invariants :=
  (((S.geom.coefficients α₀).h1 (κ := κ) (S.geom.fiber_cont c₀)).invariants.subtype ∘ₗ
    S.geom.restriction c₀).codRestrict _ (by
    intro x y
    obtain ⟨b,rfl⟩ := S.geom.surjective y
    change pull (pull R k) q b (S.geom.restriction c₀ x).val = (S.geom.restriction c₀ x).val
    rw [S.pull_one]
    exact (S.geom.restriction c₀ x).property b)

theorem onto_restrictOne [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicCocycles κ β)]
    (proj : InvariantProjections α₀) : Function.Surjective (S.restrictOne c) := by
  rintro ⟨x,hx⟩
  have m : x ∈ (pull (pull R k) q).invariants := fun b => hx (q b)
  rw [S.pull_one] at m
  obtain ⟨v,h⟩ := S.geom.restriction_onto c₀ proj ⟨x,m⟩
  have e := congrArg Subtype.val h
  exact ⟨v,Subtype.ext e⟩

theorem exact (x : adicH1 κ α₀) :
    S.restrictOne c x = 0 ↔ ∃ v, (S.inflate ρ).first κ v = x := by
  refine Iff.trans ?_ (S.geom.fromQuotient_exact (S.pull_zero ρ) c₀ x)
  constructor <;> intro h <;> have e := congrArg Subtype.val h <;> exact Subtype.ext e

variable [CompactSpace B] [CompactSpace Q] [T2Space U] [IsTopologicalGroup U]

theorem equivariant_inflate (d : PlaceContinuous κ (pull L k)) (a : A) (x : adicH1 κ (pull L k)) :
    (S.total.coefficients ρ).h1 c₀ a ((S.inflate ρ).first κ x) =
      (S.inflate ρ).first κ ((S.base.coefficients L).h1 d (p a) x) := by
  refine (S.inflate ρ).natural c₀ d _ _ _ _ ?_ ?_ x
  · intro v
    exact congrArg (fun T : End ℂ (β).invariants => (T v).val) (S.directZero_comp ρ a).symm
  intro b
  rw [NormalInclusion.coefficients_act,S.quotient_action,map_inv]
  rfl

theorem equivariant_restriction (a : A) (x : adicH1 κ α₀) :
    S.restrictOne c ((S.total.coefficients ρ).h1 c₀ a x) =
      (S.base.coefficients R).h0 (p a) (S.restrictOne c x) := by
  apply Subtype.ext
  change (CoefficientMap.restrict α₀ S.geom.continuous).first κ
      ((S.total.coefficients ρ).h1 c₀ a x) =
    R (p a) ((CoefficientMap.restrict α₀ S.geom.continuous).first κ x)
  rw [S.directOne_comp]
  exact ((CoefficientMap.restrict α₀ S.geom.continuous).natural
    (κ := κ) (c.comp S.fiber.continuous) c₀ (S.fiber.coefficients ρ)
    (S.total.coefficients ρ) a a (fun v => rfl) (fun b => (S.compare_action _ b).symm) x).symm

end FiberSequence

end CatLib.Frobenius.External.Companion
