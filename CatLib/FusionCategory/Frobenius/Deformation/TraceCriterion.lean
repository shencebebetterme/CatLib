/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:55:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.SimpleTraces

/-! # From the simple trace assertion to fixed-system finiteness

The Frobenius comparison is only needed after a finite extension of the
constant field, which may depend on the simple factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
variable {P : ProfiniteGrp.{0}} {F : P →* P} {j : Binary.Words →* P}
    {D : Type} [Fintype D] [DecidableEq D] {L : MRep P D (Series ℓ)}
    {V : Type} [AddCommGroup V] [Module (SeriesClosure ℓ) V]
    [FiniteDimensional (SeriesClosure ℓ) V] {ρ : Representation (SeriesClosure ℓ) P V}

theorem LineAction.trace (r : LineAction p P F) (a : Away p P) (d : DenseRange j)
    (h : SimpleTrace ℓ p) (t : Adic L) (n : 3 ≤ finrank (SeriesClosure ℓ) V)
    (u : Coefficients (scalar (seriesMap ℓ) L) ρ) (s : ρ.IsIrreducible)
    (b : (range (LinearMap.det.comp ρ)).Finite) (c : Binary.peripheral (ρ.comp j))
    (T : End (SeriesClosure ℓ) V) (w : IsUnit T) (z : LinearMap.det T = 1)
    (m : ∀ g, T * ρ g = ρ (F g) * T) (g : P) :
    IsIntegral (ZMod ℓ) (LinearMap.trace (SeriesClosure ℓ) V (ρ g)) := by
  obtain ⟨x,rfl⟩ := r.onto g
  apply h r.k V (ρ.comp r.η) _ x
  exact {
    rank := n
    simple := simple_comp s r.onto
    det := b.subset (range_subset_iff.mpr fun y => ⟨r.η y,rfl⟩)
    model := ⟨D,_,_,L.comp r.η,t.comp ⟨r.η,r.continuous⟩,u.comp r.η⟩
    outside := fun y hy => (congrArg ρ (r.outside y hy)).trans (map_one ρ)
    tame := ⟨P,r.η,ρ,j,a,r.continuous,r.onto,d,c,rfl⟩
    β := r.β
    coord := r.coord
    base := r.base
    S := T
    unit := w
    normalized := z
    acts := fun y l v => (m _).trans (congrArg (fun x => ρ x * T) (r.acts y l v).symm) }

theorem SimpleTrace.series (h : SimpleTrace ℓ p) (a : Away p P) (d : DenseRange j)
    (o : Surjective F) (c : CuspPowers j F)
    (r : ∀ n : ℕ, 0 < n → Nonempty (LineAction p P (Pencil.power F n)))
    (t : Adic L) {U : Matrix D D (Series ℓ)} (u : Intertwines (L.comp F) L U) :
    (range L).Finite := by
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod ℓ) (SeriesClosure ℓ)) ℓ
    (Fact.out : ℓ.Prime).ne_zero
  have : IsAdicComplete (maximalIdeal (Series ℓ)) (Series ℓ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  apply simple_factors (ℓ := ℓ) seriesMap_injective t d o c u
  intro W _ _ _ π k l y b e n m
  exact (r n m).some.trace a d h t k l y b e

theorem SimpleTrace.fixed (h : SimpleTrace ℓ p) (a : Away p P) (d : DenseRange j)
    (o : Surjective F) (c : CuspPowers j F)
    (r : ∀ n : ℕ, 0 < n → Nonempty (LineAction p P (Pencil.power F n))) :
    FixedFinite ℓ p F := by
  intro R _ _ _ _ _ _ _ k I _ _ B t _ U u
  cases finite_or_infinite R with
  | inl => exact (Set.finite_univ (α := Matrix I I R)).subset (subset_univ _)
  | inr i =>
    let := ZMod.algebra R ℓ
    obtain ⟨_,_,_,e,y⟩ := k.parameterize (ZMod ℓ) i
    let v := Module.finBasis (Series ℓ) R
    have w : Intertwines ((overSeries v B).comp F) (overSeries v B) (baseMatrix I v U) := by
      refine ⟨u.unit.map _,fun g => ?_⟩
      exact (map_mul (baseMatrix I v) U (B g)).symm.trans
        ((congrArg (baseMatrix I v) (u.commutes g)).trans (map_mul _ _ _))
    have m := h.series a d o c r (t.restrictScalars v y) w
    apply Set.Finite.of_finite_image (f := baseMatrix I v) _ (restrict_injective v).injOn
    rw [← range_comp]
    exact m

end CatLib.Frobenius.Deformation
