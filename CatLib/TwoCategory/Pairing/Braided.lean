/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:57:42 +08:00
-/
module

public import CatLib.TwoCategory.Pairing.Crossing
public import CatLib.TwoCategory.Gray.Braided.Hexagon

/-! # Pseudonatural equivalence and the hexagon modifications -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pairing
open CategoryTheory Gray
open scoped Bicategory
variable {A P : Type*} [AddCommGroup A] [AddCommGroup P] (χ : Table A P)
local notation "B" => Surface A P
local notation "G" => gray A P
set_option backward.isDefEq.respectTransparency false

/-- Forward crossing as a Gray crossing. -/
def positive : Gray.Crossing G := crossing χ

/-- The inverse crossing uses the transposed inverse character. -/
def negative : Gray.Crossing G where
  app := switch
  naturality {x y} f := scale
    (show f.1.label + f.2.label + 0 = 0 + (f.2.label + f.1.label) by
      rw [add_zero, zero_add, add_comm])
    (χ x.2.label (-f.1.label)) ((χ x.2.label).val_isUnit _).ne_zero
  naturality_naturality {x y} {f g} a := by
    apply Cell.ext
    change a.1.coeff * a.2.coeff * χ x.2.label (-g.1.label) =
      χ x.2.label (-f.1.label) * (a.2.coeff * a.1.coeff)
    by_cases h : a.1.coeff = 0
    · simp [h]
    · rw [a.1.support h, mul_comm a.2.coeff, mul_comm]
  naturality_id x := by
    apply Cell.ext
    change χ x.2.label (-0) * (1 * 1 * 1) = 1 * (1 * 1)
    simp
  naturality_comp {x y z} f g := by
    apply Cell.ext
    change χ x.2.label (-(f.1.label + g.1.label)) * (1 * 1 * 1) =
      1 * (1 * (χ y.2.label (-g.1.label) * (1 * (χ x.2.label (-f.1.label) * 1))))
    rw [← f.2.fixed, neg_add_rev, AddChar.map_add_eq_mul]
    simp

/-- Both cancellation modifications have coefficient one. -/
def equivalence : CrossingEquivalence G where
  forward := positive χ
  backward := negative χ
  cancel := {
    cell := fun _ _ => identify (zero_add 0)
    natural := fun {x _ _ _} _ g => by
      apply Iso.ext
      apply Cell.ext
      change (1 : ℂ) * (1 * 1) =
        (1 * (χ x.label g.label * (1 * (χ x.label (-g.label) * 1)))) * 1
      simp [← AddChar.map_add_eq_mul] }
  cancelRev := {
    cell := fun _ _ => identify (zero_add 0)
    natural := fun {_ _ y _} f _ => by
      apply Iso.ext
      apply Cell.ext
      change (1 : ℂ) * (1 * 1) =
        (1 * (χ y.label (-f.label) * (1 * (χ y.label f.label * 1)))) * 1
      simp [← AddChar.map_add_eq_mul] }

omit [AddCommGroup A] in
theorem rebase_coeff {x y z w : B} {f g : x ⟶ y} {u v : z ⟶ w}
    (i : f ≅ g) (s : x = z) (t : y = w) (p : HEq f u) (q : HEq g v) :
    (Gray.Crossing.rebase i s t p q).hom.coeff = i.hom.coeff := by
  subst z w
  cases p
  cases q
  rfl

omit [AddCommGroup A] in
theorem paste_coeff {x x' y y' z z' : B} {f : x ⟶ x'} {g : y ⟶ y'} {h : z ⟶ z'}
    {a : x ⟶ y} {a' : x' ⟶ y'} {b : y ⟶ z} {b' : y' ⟶ z'}
    (p : f ≫ a' ≅ a ≫ g) (q : g ≫ b' ≅ b ≫ h) :
    (Gray.Crossing.paste p q).hom.coeff = p.hom.coeff * q.hom.coeff := by
  change 1 * (p.hom.coeff * (1 * (q.hom.coeff * 1))) = _
  simp

omit [AddCommGroup A] in
theorem label_eqToHom {x y : B} (p : x = y) : (eqToHom p).label = 0 := by
  subst y
  rfl

variable {x x' y y' z z' : Surface A P}
  (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z')

theorem slideR_coeff :
    ((positive χ).slideR f g h).hom.coeff = χ x.label g.label := by
  change 1 * ((χ x.label g.label * (1 * 1)) * 1) = _
  simp

theorem slideL_coeff :
    ((positive χ).slideL f g h).hom.coeff = χ y.label h.label := by
  change 1 * (((1 * 1) * χ y.label h.label) * 1) = _
  simp

theorem squareR_coeff :
    ((positive χ).squareR f g h).hom.coeff = χ x.label g.label * χ x.label h.label := by
  unfold Gray.Crossing.squareR
  simp only [rebase_coeff, paste_coeff, slideR_coeff, slideL_coeff]

theorem squareS_coeff :
    ((positive χ).squareS f g h).hom.coeff = χ y.label h.label * χ x.label h.label := by
  unfold Gray.Crossing.squareS
  simp only [rebase_coeff, paste_coeff, slideR_coeff, slideL_coeff]

/-- Both hexagons are invertible modifications. The naturality on
arbitrary triples of wires is the corresponding character identity. -/
def hexagons : (positive χ).Hexagons where
  R X Y Z := identify (by
    change (0 : P) = (eqToHom ((gray A P).assoc_obj X Y Z).symm).label +
      ((0 + 0) + ((eqToHom ((gray A P).assoc_obj Y X Z)).label +
        ((0 + 0) + (eqToHom ((gray A P).assoc_obj Y Z X).symm).label)))
    simp [label_eqToHom])
  S X Y Z := identify (by
    change (0 : P) = (eqToHom ((gray A P).assoc_obj X Y Z)).label +
      ((0 + 0) + ((eqToHom ((gray A P).assoc_obj X Z Y).symm).label +
        ((0 + 0) + (eqToHom ((gray A P).assoc_obj Z X Y)).label)))
    simp [label_eqToHom])
  naturalR {X _ Y _ Z _} a b d := by
    apply Iso.ext
    apply Cell.ext
    change 1 * ((positive χ).squareR a b d).hom.coeff = χ X.label (b.label + d.label) * 1
    rw [squareR_coeff, AddChar.map_add_eq_mul, one_mul, mul_one]
  naturalS {X _ Y _ Z _} a b d := by
    apply Iso.ext
    apply Cell.ext
    change 1 * ((positive χ).squareS a b d).hom.coeff = χ (X.label + Y.label) d.label * 1
    rw [squareS_coeff, map_add, AddChar.add_apply, one_mul, mul_one, mul_comm]

end CatLib.TwoCategory.Pairing
