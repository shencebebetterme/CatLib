/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:03:52 +08:00
-/
module

public import CatLib.TwoCategory.Center.Crossing
public import CatLib.TwoCategory.Gray.Braided.Hexagon

/-! # The center hexagons as invertible modifications

The right expansion records the half-braiding compositor. The other
expansion is strict because product adds the two compositors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.HigherCenter
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {G K : Type*} [Group G] [AddCommGroup K]
local notation "C" => Z₁ G K
local notation "T" => gray (I := Unit) (G := G) (K := K) (L := Central (MonoidHom.id G))
local notation "Ω" => Central (MonoidHom.id G)

theorem rebase_value {x y z w : C} {f g : x ⟶ y} {u v : z ⟶ w}
    (i : f ≅ g) (s : x = z) (t : y = w) (p : HEq f u) (q : HEq g v) :
    (Gray.Crossing.rebase i s t p q).hom.app () = i.hom.app () := by
  subst z w
  cases p
  cases q
  rfl

theorem paste_value {x x' y y' z z' : C} {f : x ⟶ x'} {g : y ⟶ y'} {h : z ⟶ z'}
    {a : x ⟶ y} {a' : x' ⟶ y'} {b : y ⟶ z} {b' : y' ⟶ z'}
    (p : f ≫ a' ≅ a ≫ g) (q : g ≫ b' ≅ b ≫ h) :
    (Gray.Crossing.paste p q).hom.app () = p.hom.app () + q.hom.app () := by
  change 0 + (p.hom.app () + (0 + (q.hom.app () + 0))) = _
  simp

theorem cmp_eqToHom {x y : C} (p : x = y) (a : G) : (eqToHom p).cmp () () a = 0 := by
  subst y
  rfl

variable {x x' y y' z z' : Z₁ G K}
  (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z')

theorem slideR_value :
    ((positive (G := G) (K := K)).slideR f g h).hom.app () = f.cmp () () y.label.val := by
  change 0 + ((f.cmp () () y.label.val + (0 + 0)) + 0) = _
  simp

theorem slideL_value :
    ((positive (G := G) (K := K)).slideL f g h).hom.app () = g.cmp () () z.label.val := by
  change 0 + (((0 + 0) + g.cmp () () z.label.val) + 0) = _
  simp

theorem squareR_value :
    ((positive (G := G) (K := K)).squareR f g h).hom.app () =
      f.cmp () () y.label.val + f.cmp () () z.label.val := by
  unfold Gray.Crossing.squareR
  simp only [rebase_value, paste_value, slideR_value, slideL_value]

theorem squareS_value :
    ((positive (G := G) (K := K)).squareS f g h).hom.app () =
      g.cmp () () z.label.val + f.cmp () () z.label.val := by
  unfold Gray.Crossing.squareS
  simp only [rebase_value, paste_value, slideR_value, slideL_value]


/-- The naturality equation for the first hexagon is precisely the
comparison square for the first gauge at the other two labels. -/
def hexagons : (positive (G := G) (K := K)).Hexagons where
  R X Y Z := scalarIso (by
    apply Gauge.ext
    funext i j a
    cases i
    cases j
    change commutator X (Y.label * Z.label) a =
      (eqToHom ((T).assoc_obj X Y Z).symm).cmp () () a +
      ((commutator X Y.label a + 0) + ((eqToHom ((T).assoc_obj Y X Z)).cmp () () a +
        ((0 + commutator X Z.label a) + (eqToHom ((T).assoc_obj Y Z X).symm).cmp () () a)))
    simp [cmp_eqToHom, commutator_product]) (X.cell () () () Y.label.val Z.label.val)
  S X Y Z := Change.zeroIso (by
    apply Gauge.ext
    funext i j a
    cases i
    cases j
    change commutator (product X Y) Z.label a =
      (eqToHom ((T).assoc_obj X Y Z)).cmp () () a +
      ((0 + commutator Y Z.label a) + ((eqToHom ((T).assoc_obj X Z Y).symm).cmp () () a +
        ((commutator X Z.label a + 0) + (eqToHom ((T).assoc_obj Z X Y)).cmp () () a)))
    simp only [cmp_eqToHom, commutator, product]
    abel)
  naturalR {X X' Y Y' Z Z'} a b d := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    change X'.cell () () () Y'.label.val Z'.label.val +
      ((positive (G := G) (K := K)).squareR a b d).hom.app () =
        a.cmp () () (Y.label.val * Z.label.val) + X.cell () () () Y.label.val Z.label.val
    rw [squareR_value, ← b.point, ← d.point]
    linear_combination (norm := abel) -a.square () () () Y.label.val Z.label.val
  naturalS {X _ Y _ Z _} a b d := by
    apply Iso.ext
    apply Change.ext
    funext i
    cases i
    change 0 + ((positive (G := G) (K := K)).squareS a b d).hom.app () =
      a.cmp () () Z.label.val + b.cmp () () Z.label.val + 0
    rw [squareS_value]
    abel

end CatLib.TwoCategory.HigherCenter
