/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:47:13 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.Tower
public import CatLib.BraidGroup.Positive

/-! # Hecke representations of positive and ordinary braids

For arbitrary parameters the positive Artin monoid maps to the Hecke
algebra. If the constant coefficient is invertible, this extends to the
braid group. Every braid representation satisfying the quadratic relation
factors uniquely through this map.
-/

@[expose] public section
namespace CatLib.HeckeAlgebra
open ArtinBraid

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- Positive crossings act by the standard generators. -/
def positive (n : ℕ) : PositiveBraidMonoid n →* HeckeAlgebra R a b n :=
  PositiveBraidMonoid.lift (T a b) (T_comm a b) (fun i j h => T_braid a b i j h.symm)

@[simp] theorem positive_σ (i : Fin (n - 1)) :
    positive a b n (PositiveBraidMonoid.σ i) = T a b i := by
  simp [positive]

variable [Invertible b]

/-- The braid representation in the Hecke algebra. -/
def braid (n : ℕ) : GroupOn n →* HeckeAlgebra R a b n :=
  (Units.coeHom _).comp (ArtinBraid.lift
    (fun i => unitOfQuadratic a b (T a b i) (T_mul_self a b i))
    (fun i j h => Units.ext (T_comm a b i j h))
    (fun i j h => Units.ext (T_braid a b i j h)))

@[simp] theorem braid_generator (i : Fin (n - 1)) :
    braid a b n (generator n i) = T a b i := by
  rw [braid, MonoidHom.comp_apply, lift_generator]
  rfl

theorem braid_comp_positive (n : ℕ) :
    (braid a b n).comp (PositiveBraidMonoid.toBraidGroup n) = positive a b n := by
  refine PositiveBraidMonoid.hom_ext fun i => ?_
  rw [MonoidHom.comp_apply, PositiveBraidMonoid.toBraidGroup_σ, positive_σ]
  exact braid_generator a b i

variable {A : Type*} [Semiring A] [Algebra R A] (ρ : GroupOn n →* A)
    (hq : ∀ i, ρ (generator n i) * ρ (generator n i) =
      a • ρ (generator n i) + algebraMap R A b)

omit [Invertible b] in
/-- A quadratic braid representation induces an algebra action. -/
def liftBraid : HeckeAlgebra R a b n →ₐ[R] A :=
  lift a b (fun i => ρ (generator n i)) hq
    (fun i j h => by
      simp only [← map_mul]
      exact congrArg ρ (GroupOn.σ_braid h.symm))
    (fun i j h => by
      simp only [← map_mul]
      exact congrArg ρ (GroupOn.σ_comm h))

omit [Invertible b] in
@[simp] theorem liftBraid_T (i : Fin (n - 1)) :
    liftBraid a b ρ hq (T a b i) = ρ (generator n i) := by
  rw [liftBraid, lift_T]

@[simp] theorem liftBraid_comp :
    (liftBraid a b ρ hq).toMonoidHom.comp (braid a b n) = ρ := by
  have e : ((liftBraid a b ρ hq).toMonoidHom.comp (braid a b n)).toHomUnits =
      ρ.toHomUnits := by
    apply GroupOn.hom_ext
    intro i
    apply Units.ext
    change liftBraid a b ρ hq (braid a b n (generator n i)) = ρ (generator n i)
    rw [braid_generator, liftBraid_T]
  exact MonoidHom.ext fun x => congrArg Units.val (DFunLike.congr_fun e x)

@[simp] theorem liftBraid_apply (x : GroupOn n) :
    liftBraid a b ρ hq (braid a b n x) = ρ x :=
  DFunLike.congr_fun (liftBraid_comp a b ρ hq) x

include hq in
/-- The Hecke algebra is universal for quadratic braid representations. -/
theorem existsUnique_liftBraid :
    ∃! f : HeckeAlgebra R a b n →ₐ[R] A,
      f.toMonoidHom.comp (braid a b n) = ρ := by
  refine ⟨_, liftBraid_comp a b ρ hq, fun f hf => algHom_ext a b fun i => ?_⟩
  have e := DFunLike.congr_fun hf (generator n i)
  change f (braid a b n (generator n i)) = ρ (generator n i) at e
  rwa [liftBraid_T, ← braid_generator]

variable {a b}
omit [Invertible b] in
/-- The image of a Hecke action is generated as an algebra by its crossings. -/
theorem range_eq_adjoin (f : HeckeAlgebra R a b n →ₐ[R] A) :
    f.range = Algebra.adjoin R (Set.range fun i => f (T a b i)) := by
  change f.range = Algebra.adjoin R (Set.range (f ∘ T a b))
  rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_T, Algebra.map_top]

end CatLib.HeckeAlgebra
