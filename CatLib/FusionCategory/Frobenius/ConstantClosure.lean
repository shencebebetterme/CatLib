/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:10:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricDetectors

/-! # Realizing geometric symmetries in a common algebraic closure -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension

variable {R l K : Type} [CommRing R] [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension R} {C : Constants P l}

structure Realization (C : Constants P l) (K : Type) [Field K]
    [Algebra (AlgebraicClosure l) K] where
  j : P.S →+* K
  inj : Injective j
  constant : ∀ b, j (C.i b) = algebraMap (AlgebraicClosure l) K b
  lift : ∀ a : C.degree.ker, ∃ g : Gal(K/(AlgebraicClosure l)), ∀ s, g (j s) = j (a.val • s)
  faithful : ∀ g : P.G, (∀ s : P.S, g • s = s) → g = 1
  above : ∀ F : IntermediateField (AlgebraicClosure l) K,
    (∀ r : R, j (algebraMap R _ r) ∈ F) →
      Algebra.IsAlgebraic F K ∧ ∀ s, IsSeparable F (j s)

theorem fixed_constants (a : P.G) :
    C.degree a = 1 ↔ ∀ b, a • C.i b = C.i b := by
  constructor
  · intro e b
    rw [← C.acts,e,map_one]
    rfl
  intro h
  apply C.unique
  intro b
  rw [C.acts,h,map_one]
  rfl

variable [IsDomain R] [IsIntegrallyClosed R]

theorem realize (C : Constants (generic R) l) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra (AlgebraicClosure l) K) (_ : IsAlgClosed K),
      Nonempty (Realization C K) := by
  let E := FractionRing R
  let Ω := AlgebraicClosure E
  let j := (algebraMap (Sep R) Ω).comp (LiftRing R).val.toRingHom
  let _ := (j.comp C.i).toAlgebra
  have act (a : Gal(Ω/E)) (s : LiftRing R) :
      j (a.restrictNormal (Sep R) • s) = a (j s) :=
    a.restrictNormal_commutes (Sep R) s.val
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,j,
    (algebraMap (Sep R) Ω).injective.comp Subtype.val_injective,fun _ => rfl,?_,?_,?_⟩
  · intro b
    obtain ⟨a,e⟩ := AlgEquiv.restrictNormalHom_surjective (F := E) (K₁ := Sep R) Ω b.val
    have h (s) : a (j s) = j ((show Deck R from b.val) • s) := by
      rw [← act,show a.restrictNormal (Sep R) = (show Deck R from b.val) from e]
    refine ⟨{ a.toRingEquiv with commutes' := ?_ },h⟩
    intro c
    exact (h (C.i c)).trans (congrArg j (((fixed_constants (C := C) _).mp b.property) c))
  · intro g hg
    change (show Deck R from g) = 1
    let u : Deck R := g
    apply AlgEquiv.ext
    intro x
    obtain ⟨b,nb,s,hs⟩ := Jets.clear_field (R := R) x
    have eq : u s.val = s.val := congrArg (fun y : LiftRing R => y.val) (hg s)
    have eb : u (algebraMap R (Sep R) b) = algebraMap R (Sep R) b :=
      congrArg Subtype.val (deck_base u b)
    rw [hs,map_mul,eb] at eq
    have nz : algebraMap R (Sep R) b ≠ 0 := fun e =>
      nb ((map_eq_zero_iff _ (lift_injective R)).mp (Subtype.ext e))
    exact mul_left_cancel₀ nz eq
  intro F incl
  have mem (t : E) : algebraMap E Ω t ∈ F := by
    obtain ⟨r,u,_,rfl⟩ := IsFractionRing.div_surjective R t
    rw [map_div₀]
    have e (r : R) : algebraMap E Ω (algebraMap R E r) ∈ F := by
      rw [IsScalarTower.algebraMap_apply E (Sep R) Ω,
        ← IsScalarTower.algebraMap_apply R E (Sep R)]
      exact incl r
    exact F.div_mem (e _) (e _)
  let _ := ((algebraMap E Ω).codRestrict F mem).toAlgebra
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨Algebra.IsAlgebraic.tower_top (K := E) F,fun s => ?_⟩
  let t := IsScalarTower.toAlgHom E (Sep R) Ω
  exact IsSeparable.tower_top F (IsSeparable.map t t.injective
    (Algebra.IsSeparable.isSeparable E (show LiftRing R from s).val))

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
