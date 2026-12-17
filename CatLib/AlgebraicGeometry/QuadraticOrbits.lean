/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:00:01 +08:00
-/
module

public import CatLib.AlgebraicGeometry.FamilyAlgebra
public import CatLib.AlgebraicGeometry.RigidOrbits

/-!
# A finiteness criterion for quadratic structures

Consider structures `v(x)` in a finite-dimensional space with identities
`L(v(x), v(x)) = 0`. Suppose all solutions of the linearized identities arise
from the differential of an algebraic parametrization of the equivalence class.
Then only finitely many classes occur. The identities need not be a presentation
of the whole structure space. This is useful for tensorators, where invertibility
is a separate condition.
-/

@[expose] public section
noncomputable section

namespace CatLib.Affine

open TrivSqZeroExt

variable {k B X Y T V W : Type*} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]
    {v : X → V} {P : Parameters k B Y T} {u : Y → X} {d : T → V}

/-- The derivative of a quadratic identity constrains every dual point. -/
theorem variation_quadratic (L : V →ₗ[k] V →ₗ[k] W) (hL : ∀ x, L (v x) (v x) = 0)
    {x : X} (p : familyAlgebra k v →ₐ[k] DualNumber k)
    (hp : (residueDual k).comp p = Family.point k v x) :
    L (Family.variation k v p) (v x) + L (v x) (Family.variation k v p) = 0 := by
  have h := Family.regular k v x p hp
  exact (h.bilinear h L).zero_derivative hL ()

/-- The values of a regular parametrization at a point and on its tangent
vectors determine the lifting criterion over dual numbers. -/
theorem liftsDualPoints_of_exact (L : V →ₗ[k] V →ₗ[k] W) (hL : ∀ x, L (v x) (v x) = 0)
    (f : familyAlgebra k v →ₐ[k] B)
    (he : (P.eval P.base).comp f = Family.point k v (u P.base))
    (hd : ∀ t i, (P.tangent t (f (Family.coord k v i))).snd =
      (Module.finBasis k V).coord i (d t))
    (exactness : ∀ z, L z (v (u P.base)) + L (v (u P.base)) z = 0 → ∃ t, d t = z) :
    LiftsDualPoints f (P.eval P.base) := by
  intro p hp
  obtain ⟨t, ht⟩ := exactness _ (variation_quadratic L hL p (hp.trans he))
  refine ⟨P.tangent t, P.residue t, Family.hom_ext k v fun i => ?_⟩
  apply TrivSqZeroExt.ext
  · exact DFunLike.congr_fun (show (residueDual k).comp ((P.tangent t).comp f) =
      (residueDual k).comp p by rw [← AlgHom.comp_assoc, P.residue, hp]) _
  · rw [AlgHom.comp_apply, hd, ht]
    simp [Family.variation, Module.Basis.coord_apply, Finsupp.single_apply]

/-- A quadratic identity, a regular parametrization of every class, and
exactness of the linearized equation suffice for a finite quotient. -/
theorem finite_quadratic_quotient [IsAlgClosed k] [IsDomain B]
    [Algebra.FiniteType k B] [Algebra.FormallySmooth k B]
    (r : Setoid X) (hv : Function.Injective v)
    (L : V →ₗ[k] V →ₗ[k] W) (hL : ∀ x, L (v x) (v x) = 0)
    (P : Parameters k B Y T) (surj : Function.Surjective P.eval)
    (act : X → Y → X) (base : ∀ x, act x P.base = x)
    (orbit : ∀ x z, r z x ↔ ∃ y, act x y = z) (der : X → T → V)
    (reg : ∀ x, P.Regular (fun y => v (act x y)) (der x))
    (exactness : ∀ x z, L z (v x) + L (v x) z = 0 → ∃ t, der x t = z) :
    Finite (Quotient r) := by
  have := familyAlgebra_finiteType k v
  have := Algebra.FiniteType.isNoetherianRing k (familyAlgebra k v)
  choose f hf df using fun x => Family.exists_pullback (u := act x) (v := v) (reg x)
  let chart : OrbitChart k (familyAlgebra k v) B r := {
    point := Family.point k v
    injective := Family.point_injective k v hv
    orbitMap := f
    image := by
      intro x
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        obtain ⟨y, rfl⟩ := surj p
        exact ⟨act x y, (orbit x _).mpr ⟨y, rfl⟩, (hf x y).symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨y, rfl⟩ := (orbit x w).mp hw
        exact ⟨P.eval y, hf x y⟩ }
  apply chart.finite_quotient
  intro x
  have he : (P.eval P.base).comp (f x) = Family.point k v x := by rw [hf, base]
  apply chart.rigidAt_of_tangentSurjective (x := x) (e := P.eval P.base) he
  apply LiftsDualPoints.tangentSurjective
  exact liftsDualPoints_of_exact (P := P) (d := der x) (u := act x) L hL (f x)
    (hf x P.base) (df x) (by rw [base]; exact exactness x)

end CatLib.Affine
