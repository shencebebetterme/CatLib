/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:14:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticSamples
public import CatLib.FusionCategory.Frobenius.PadicCoefficients

/-! # Arithmetic transport for every finite monodromy system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology External Hodge
variable {n a b c d r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {S : FourForms V r}

open Filter Topology

section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [DiscreteTopology H]

/-- A fixed finite quotient cannot distinguish sufficiently small words
from the identity in any specified interval splitting. -/
theorem eventually_split (T : Intervals G n) (q : G →ₜ* H) (a b c : ℕ) :
    ∀ᶠ f in 𝓝 (1 : FreePair), q (split T f a b c) = 1 := by
  induction c with
  | zero => exact Eventually.of_forall fun _ => map_one _
  | succ c ih =>
    by_cases l : b < c
    · let u := q.comp (evaluate (T.t a c) (T.t b (c+1)))
      have e : ∀ᶠ f in 𝓝 (1 : FreePair), u f = 1 :=
        (isOpen_discrete ({1} : Set H) |>.preimage u.continuous).mem_nhds (map_one u)
      filter_upwards [ih,e] with f m v
      rw [split_more l,map_mul,m,mul_one]
      exact v
    exact Eventually.of_forall fun f => by rw [split_short (by omega),map_one]

end

open External.Companion (incl)

theorem finite_prepared (κ : ℂ ≃+* PadicAlgCl ℓ)
    (τ : Representation ℂ (Ordered r n) V) (h : (Set.range τ).Finite) :
    Prepared κ τ := by
  let H := τ.toHomUnits.range
  let e : H →* End ℂ V := (Units.coeHom _).comp H.subtype
  have eq (g) : e (τ.toHomUnits.rangeRestrict g) = τ g := rfl
  have inj : Injective e := fun _ _ x => Subtype.ext (Units.ext x)
  have : Finite H := by
    have k : (Set.range e).Finite := h.subset (by
      rintro _ ⟨w,rfl⟩
      obtain ⟨g,rfl⟩ := τ.toHomUnits.rangeRestrict_surjective w
      exact ⟨g,(eq g).symm⟩)
    let := k.fintype
    exact Finite.of_injective (Set.rangeFactorization e) (fun _ _ x => inj (congrArg Subtype.val x))
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  obtain ⟨q,t⟩ := extend_compact τ.toHomUnits.rangeRestrict
  let ρ : Representation ℂ (GroupOf r n) V := e.comp q.toMonoidHom
  refine ⟨ρ,fun l => ?_,MonoidHom.ext (fun g => ?_),?_,?_⟩
  · exact (continuous_of_discreteTopology (f := fun w : H => κ (l (e w)))).comp q.continuous
  · exact (congrArg e (t g)).trans (eq g)
  · intro a b c d _ _ _ _
    apply RepresentationTheory.semisimple_of_finite_image
    apply (Set.finite_range e).subset
    rintro _ ⟨w,rfl⟩
    exact ⟨q (evaluate ((ordered r n).t a c) ((ordered r n).t b d) w),rfl⟩
  have all : ∀ᶠ f in 𝓝 (1 : FreePair), ∀ i j : Fin (n+1),
      q (split (ordered r n) f 0 i j) = 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_split _ q _ _ _
  filter_upwards [all] with f l
  refine fun _ => ⟨1,isUnit_one,fun i j ij jn => ?_⟩
  have v : ρ (split (ordered r n) f 0 i j) = 1 :=
    (congrArg e (l ⟨i,by omega⟩ ⟨j,by omega⟩)).trans (map_one e)
  rw [v,mul_one]
  exact Commute.one_right _

/-- One section for the entire finite-image part of the test. The
twisted cocycles themselves are unrestricted. -/
theorem finite_pentagon (a : WeightedOrdered r 5) (hr : 0 < r)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ ρ : Representation ℂ (Ordered r 5) V, (Set.range ρ).Finite →
      ∃ h : EdgeSemisimple ρ Five.chart, SimpleTests S ρ Five.chart h := by
  obtain ⟨κ⟩ := padic_iso 2
  obtain ⟨S,h⟩ := prepared_pentagon a hr κ V
  exact ⟨S,fun ρ u => h ρ (finite_prepared κ ρ u)⟩

end Association

end CatLib.Frobenius.Growth
