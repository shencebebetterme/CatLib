/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger
/-
Graded vector spaces in the matrix model: centralizers and the Müger centre for the braiding
of an abelian 3-cocycle, and the braided functor induced by a homomorphism of groups.
-/
public import CatLib.GroupTheory.AbelianThreeCocycle.Basic
public import CatLib.Models.GradedVec.Scalar.Braided.Laws
public import CatLib.Models.GradedVec.Scalar.Fusion
public import CatLib.Models.GradedVec.Scalar.Pushforward

@[expose] public section
/-! # Centralizers in the braided category `Vec_G^(ω,c)` -/

universe u v v₁ v₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] {ζ : AbelianThreeCocycle.cocycles G kˣ}

section SelfBraiding

/-- The entry of the braiding at a pair of basis vectors and the exchanged pair. -/
theorem mat_braiding_hom_swap (X Y : VecG k (AbelianThreeCocycle.associator ζ)) (i : X.ι)
    (j : Y.ι) : mat (β_ X Y).hom (i, j) (j, i) = (ζ.1.2 (X.deg i) (Y.deg j) : k) := by
  rw [mat_braiding_hom]
  exact ite_eq_left rfl

end SelfBraiding

end VecG

end CatLib.TensorCategory

/-! ## Change of group for the braided category `Vec_G^(ω,c)` -/

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {H : Type v₁} [CommGroup H] {G : Type v₂} [CommGroup G]

/-- A homomorphism of abelian groups compatible with abelian 3-cocycles: both components of
the abelian 3-cocycle of the target, restricted along the homomorphism, are those of the
source. -/
structure AbelianCocycleHom (ζH : AbelianThreeCocycle.cocycles H kˣ) (ζG : AbelianThreeCocycle.cocycles G kˣ)
    extends CocycleHom (AbelianThreeCocycle.associator ζH) (AbelianThreeCocycle.associator ζG)
    where
  map_braid : ∀ a b : H, ζG.1.2 (toMonoidHom a) (toMonoidHom b) = ζH.1.2 a b

variable {ζH : AbelianThreeCocycle.cocycles H kˣ} {ζG : AbelianThreeCocycle.cocycles G kˣ}
  (φ : AbelianCocycleHom ζH ζG)

/-- The change of group functor is compatible with the braidings. -/
theorem push_braided (X Y : VecG k (AbelianThreeCocycle.associator ζH)) :
    (pushμ φ.toCocycleHom X Y).hom ≫
        pushMap (AbelianThreeCocycle.associator ζG) φ.toMonoidHom (β_ X Y).hom =
      (β_ (pushObj (AbelianThreeCocycle.associator ζG) φ.toMonoidHom X)
          (pushObj (AbelianThreeCocycle.associator ζG) φ.toMonoidHom Y)).hom ≫
        (pushμ φ.toCocycleHom Y X).hom := by
  rw [pushμ_hom_eq, pushμ_hom_eq, braiding_hom_eq, braiding_hom_eq, pushMap_mono,
    mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨x, y⟩
  rw [one_mul, mul_one]
  exact congrArg Units.val (φ.map_braid (X.deg x) (Y.deg y)).symm

/-- The change of group functor of a homomorphism compatible with abelian 3-cocycles is
braided. -/
instance pushforward_braided : (pushforward φ.toCocycleHom).Braided where
  braided X Y := push_braided φ X Y

end VecG

end CatLib.TensorCategory
