/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:05:30 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.Restriction
public import CatLib.FusionCategory.SuperWitt.TransparentSimples
public import CatLib.FusionCategory.Symmetric.Dominant

/-! # Super spaces in integral rank

The sign character has categorical dimension -1 and carries a skew
pairing for the Koszul symmetry. Pairing two copies with the usual
alternating matrix gives a symmetric form. This realizes the
orthosymplectic convention p even and 2q odd coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits Idempotents FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

universe u
variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]

/-- The odd line is its own inverse. -/
theorem odd_square : Nonempty (SVec.oddLine k ⊗ SVec.oddLine k ≅ 𝟙_ (SVec k)) := by
  let L := SVec.oddLine k
  let := FusionCategory.simpleUnit (C := SVec k) k
  let := SVec.oddLine_simple k
  have inv := SVec.oddLine_invertible k
  let := (inv.tensor inv).simple
  exact (SVec.simple_iso_unit_or_odd k (L ⊗ L)).resolve_right
    (SVec.oddLine_tensor_not_iso k (𝟭 (SVec k)) L (centralizes_of_symmetric _ _))

/-- A nondegenerate skew form on the odd line. -/
def oddForm : SignedForm (-1 : k) (-1) (SVec k) where
  X := SVec.oddLine k
  Y := SVec.oddLine k
  pair := exactPairingOfTensorInverse (odd_square k).some.symm (odd_square k).some
  self := Iso.refl _
  dimension := by
    refine (symmetricDimension_closure k (exactPairingOfTensorInverse
      (odd_square k).some.symm (odd_square k).some)).trans ?_
    rw [symmetricDimension_eq_drinfeldDimension, SVec.drinfeldDimension_oddLine]
  symmetry := by
    rw [SVec.oddLine_crossing, Preadditive.neg_comp, Category.id_comp, neg_one_smul]

/-- The sum of m copies of a form. -/
def SignedForm.copies {k : Type*} [CommRing k] {t s : k}
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [HasFiniteBiproducts D]
    (P : SignedForm t s D) (m : ℕ) : SignedForm ((m : k) * t) s D :=
  (directSum (t := fun _ : Fin m => t) (fun _ => P)).reparam (by simp)

/-- p even and q odd lines. -/
abbrev superSpace (p q : ℕ) : SVec k :=
  ⨁ fun j : Bool => if j then (⨁ fun _ : Fin p => 𝟙_ (SVec k))
    else (⨁ fun _ : Fin q => SVec.oddLine k)

/-- The superdimension is p - q. -/
theorem dimension_superSpace (p q : ℕ) : HasDimension ((p:k) - q) (superSpace k p q) := by
  let E := (SignedForm.unit k (SVec k)).copies p
  let O := (oddForm k).copies q
  have e : HasDimension ((p:k) * 1) E.X := ⟨E.Y,E.pair,E.dimension⟩
  have o : HasDimension ((q:k) * (-1)) O.X := ⟨O.Y,O.pair,O.dimension⟩
  simpa only [mul_one, mul_neg_one, ← sub_eq_add_neg] using! e.add o

/-- A symmetric form on p even lines and q pairs of odd lines. -/
def superForm (p q : ℕ) : SignedForm ((p:k) - 2 * q) 1 (SVec k) := by
  let P := (oddForm k).double
  let Q : SignedForm (-1 + -1 : k) 1 (SVec k) :=
    { X := P.X, Y := P.Y, pair := P.pair, self := P.self, dimension := P.dimension
      symmetry := by simpa only [neg_neg] using P.symmetry }
  exact (((SignedForm.unit k (SVec k)).copies p).sum (Q.copies q)).reparam (by ring)

end CatLib.OrientedBrauer
