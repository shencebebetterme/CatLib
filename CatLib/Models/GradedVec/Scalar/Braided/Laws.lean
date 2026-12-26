/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: the braiding of an abelian 3-cocycle.
-/
public import CatLib.Models.GradedVec.Scalar.Basic
public import CatLib.Models.GradedVec.Scalar.Braided

@[expose] public section
/-! # The braiding of `Vec_G^ω` given by an abelian 3-cocycle: entries -/

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]
  {ζ : AbelianThreeCocycle.cocycles G kˣ}

/-- The braiding as a monomial morphism. -/
theorem braiding_hom_eq (X Y : VecG k (AbelianThreeCocycle.associator ζ)) :
    (β_ X Y).hom = mono (Equiv.prodComm X.ι Y.ι) (degPreserving_prodComm X Y)
      (fun p : X.ι × Y.ι => (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k)) := rfl

/-- The entries of the braiding. -/
theorem mat_braiding_hom (X Y : VecG k (AbelianThreeCocycle.associator ζ)) (p : X.ι × Y.ι)
    (q : Y.ι × X.ι) :
    mat (β_ X Y).hom p q =
      if (p.2, p.1) = q then (ζ.1.2 (X.deg p.1) (Y.deg p.2) : k) else 0 := rfl

/-- The double braiding multiplies the basis vector `(i, j)` by
`c (deg i) (deg j) * c (deg j) (deg i)`. -/
theorem double_braiding_eq (X Y : VecG k (AbelianThreeCocycle.associator ζ)) :
    (β_ X Y).hom ≫ (β_ Y X).hom =
      mono (Equiv.refl (X.ι × Y.ι)) (Obj.DegPreserving.refl (X ⊗ Y))
        (fun p : X.ι × Y.ι =>
          ((ζ.1.2 (X.deg p.1) (Y.deg p.2) * ζ.1.2 (Y.deg p.2) (X.deg p.1) : kˣ) : k)) := by
  rw [braiding_hom_eq, braiding_hom_eq, mono_comp_mono]
  exact mono_congr (fun _ => rfl) (fun _ => (Units.val_mul _ _).symm)

end VecG

end CatLib.TensorCategory
