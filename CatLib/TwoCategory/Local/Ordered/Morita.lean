/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:47:03 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Successive
public import CatLib.TwoCategory.Local.Ordered.Hom

/-! # Local modules and the Morita center of an ordered algebra

In a braided ordered ambient monoid all corner elements commute.
Thus every local module identifies with a central endobimodule.
We compare the actual Gray braidings, and separately identify the
ordinary Drinfeld center of the endomorphism category. Inverse
interfaces transport local modules by conjugation. Commutativity
forces the two algebra carriers to agree, and conjugation fixes
the underlying module carrier.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
attribute [local instance] orderedThin
namespace Local
variable {b : Braiding (gray P)}

/-- A local object supplies a central endobimodule via positive induction. -/
def asCentral (x : S.Local b) : S.cornerCenter :=
  cornerCenter.ofCorner x.obj x.fixedLeft x.fixedRight
    (fun t _ _ => commute_of_braiding b _ t)

theorem asCentral_interface (x : S.Local b) :
    x.asCentral.val = interfaces S S x.positive := rfl

/-- Forgetting centrality is inverse to positive induction. -/
def center (S : Alg P) (b : Braiding (gray P)) : S.Local b ≃o S.cornerCenter where
  toFun := asCentral
  invFun z := ofFixed S b z.val.val z.val.property.2
  left_inv _ := ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp] theorem center_one : center S b 1 = 1 := rfl

@[simp] theorem center_mul (x y : S.Local b) :
    center S b (x * y) = center S b x * center S b y :=
  Subtype.ext (Subtype.ext (commute_of_braiding b x.obj y.obj))

theorem center_symm_one : (center S b).symm 1 = 1 :=
  (center S b).injective (by rw [OrderIso.apply_symm_apply, center_one])

theorem center_symm_mul (x y : S.cornerCenter) :
    (center S b).symm (x * y) = (center S b).symm x * (center S b).symm y :=
  (center S b).injective (by rw [center_mul, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply, OrderIso.apply_symm_apply])

/-- The local 2-category is the braided ordered corner center. -/
def centerBraided (S : Alg P) (b : Braiding (gray P)) :
    StrictBraidedEquivalence (braiding S b) S.centerBraiding :=
  Thin.bundle (liftEquivalence (center S b)) (lift_strictBraided _ center_one center_mul _ _)

/-- The one-categorical comparison with the corner as a braided functor. -/
instance center_braided (S : Alg P) (b : Braiding (gray P)) :
    (center S b).equivalence.functor.Braided :=
  braidedOfThin _ center_one center_mul

/-- The ordinary Drinfeld center of the category of endobimodules
identifies with the underlying monoidal category of local modules. -/
def drinfeld (S : Alg P) (b : Braiding (gray P)) :
    S.Local b ≌ Center (EndMonoidal S) :=
  (center S b).equivalence.trans (drinfeldEquivalence S).symm

instance drinfeld_braided (S : Alg P) (b : Braiding (gray P)) :
    (drinfeld S b).functor.Braided :=
  inferInstanceAs ((center S b).equivalence.functor ⋙ (drinfeldEquivalence S).inverse).Braided

theorem drinfeld_obj (x : S.Local b) :
    ((drinfeld S b).functor.obj x).1.val = x.obj := rfl

variable (b : Braiding (gray P)) (x : S ⟶ T) (y : T ⟶ S)
    (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T)

/-- Tensor on both sides with inverse interfaces. -/
def transport (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) : S.Local b ≃o T.Local b :=
  (center S b).trans ((transportCenter x y hx hy).trans (center T b).symm)

theorem transport_obj (m : S.Local b) :
    (transport b x y hx hy m).obj = x.val * m.obj * y.val := rfl

/-- Transport agrees with the previously constructed center equivalence. -/
theorem transport_center (m : S.Local b) :
    center T b (transport b x y hx hy m) = transportCenter x y hx hy (center S b m) :=
  (center T b).apply_symm_apply _

theorem transport_one : transport b x y hx hy 1 = 1 := by
  apply (center T b).injective
  rw [transport_center, center_one, transportCenter_one, center_one]

theorem transport_mul (m n : S.Local b) :
    transport b x y hx hy (m * n) = transport b x y hx hy m * transport b x y hx hy n := by
  apply (center T b).injective
  rw [transport_center, center_mul, center_mul, transportCenter_mul,
    transport_center, transport_center]

/-- Invariance of the ordered braided 2-category of local modules under
an invertible interface. -/
def morita (hx : x ≫ y = 𝟙 S) (hy : y ≫ x = 𝟙 T) :
    StrictBraidedEquivalence (braiding S b) (braiding T b) :=
  Thin.bundle (liftEquivalence (transport b x y hx hy))
    (lift_strictBraided _ (transport_one b x y hx hy) (transport_mul b x y hx hy) _ _)

/-- The two-sided transport leaves the carrier unchanged in this
commutative ambient model. -/
theorem transport_fixed (m : S.Local b) :
    (transport b x y hx hy m).obj = m.obj := by
  have h : y.val * x.val = S.obj := congrArg Subtype.val hx
  rw [transport_obj, commute_of_braiding b x.val m.obj, mul_assoc,
    commute_of_braiding b x.val y.val, h, fixedRight]

/-- External module equivalences supply the inverse interfaces by
higher Eilenberg–Watts. -/
def ofModuleEquivalence (e : Bicategory.Equivalence (modOf S) (modOf T)) :
    StrictBraidedEquivalence (braiding S b) (braiding T b) :=
  let a := Alg.ofModuleEquivalence e
  morita b a.hom a.inv (inverse_pair a).1 (inverse_pair a).2

include b in
/-- In a braided ordered monoid the Morita class already determines
the algebra. This restricts the scope of the invariance result. -/
theorem morita_iff_eq : Nonempty (Bicategory.Equivalence S T) ↔ S = T := by
  constructor
  · rintro ⟨e⟩
    apply eq_of_obj
    have hx : e.inv.val * e.hom.val = S.obj := congrArg Subtype.val (inverse_pair e).1
    have hy : e.hom.val * e.inv.val = T.obj := congrArg Subtype.val (inverse_pair e).2
    exact hx.symm.trans ((commute_of_braiding b _ _).trans hy)
  · rintro rfl
    exact ⟨Bicategory.Equivalence.id _⟩

end Local
end CatLib.TwoCategory.Gray.Ordered.Alg
