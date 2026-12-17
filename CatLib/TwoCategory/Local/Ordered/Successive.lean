/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:46:09 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Monoidal

/-! # Successive condensation in the ordered model

An algebra internal to local `S`-modules is equivalent to an algebra
`T` equipped with an algebra map `S ⟶ T`. For this correspondence the
iterated local modules and the local modules over `T` are strictly
braided biequivalent, compatibly with free induction. This is the
ordered case of Décoppet–Xu, Lemma 3.2.1 and Proposition 3.2.2
(https://arxiv.org/abs/2307.02843).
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

/-- The carrier determines an ordered algebra and all its comparisons. -/
theorem eq_of_obj (h : S.obj = T.obj) : S = T := by
  obtain ⟨x,m,i,a,l,r,_,_⟩ := S
  obtain ⟨y,n,j,c,s,t,_,_⟩ := T
  obtain rfl : x = y := h
  obtain rfl : m = n := Subsingleton.elim _ _
  obtain rfl : i = j := Subsingleton.elim _ _
  obtain rfl : a = c := Iso.ext (Subsingleton.elim _ _)
  obtain rfl : l = s := Iso.ext (Subsingleton.elim _ _)
  obtain rfl : r = t := Iso.ext (Subsingleton.elim _ _)
  rfl

theorem hom_unique (f g : S.alg.Hom T.alg) : f = g := by
  obtain ⟨u,m,i,_,_,_⟩ := f
  obtain ⟨v,n,j,_,_,_⟩ := g
  obtain rfl : u = v := Subsingleton.elim _ _
  obtain rfl : m = n := Iso.ext (Subsingleton.elim _ _)
  obtain rfl : i = j := Iso.ext (Subsingleton.elim _ _)
  rfl

/-- Both pastings for preservation of the braided multiplication agree.
Thus a morphism of these ordered algebras is automatically braided. -/
theorem hom_braided (b : Braiding (gray P)) (f : S.alg.Hom T.alg) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (S.braided b).commute f.hom ≪≫ f.mul =
      whiskerLeftIso (b.braid.atPair _ _) f.mul ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (b.braid.slide f.hom f.hom).symm T.alg.mul ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (T.braided b).commute :=
  Iso.ext (Subsingleton.elim _ _)

theorem restrict_fixed (f : S.alg.Hom T.alg) {x : P} (h : x * T.obj = x) :
    x * S.obj = x := (restrictRight f ⟨x,h⟩).property

/-- An algebra under `S` is an algebra equipped with its structure map. -/
structure Extension (S : Alg P) where
  /-- The larger algebra. -/
  target : Alg P
  /-- The structure map. -/
  inclusion : S.alg.Hom target.alg

theorem Extension.ext {x y : Extension S} (h : x.target.obj = y.target.obj) : x = y := by
  obtain ⟨A,f⟩ := x
  obtain ⟨B,g⟩ := y
  obtain rfl : A = B := eq_of_obj h
  obtain rfl : f = g := hom_unique (S := S) (T := A) f g
  rfl

variable (b : Braiding (gray P)) (f : S.alg.Hom T.alg)

/-- The algebra `T` as an algebra in local modules over `S`. -/
def internal : Alg (S.Local b) where
  obj := Local.ofFixed S b T.obj (restrict_fixed f (idem T.alg))
  alg := algebra (leOfHom f.hom.as) (idem T.alg).le

/-- The multiplication is the factorization of the original product
through the balanced projection, which here is an identity. -/
theorem internal_mul :
    (Local.underlying S b).map (internal b f).alg.mul = T.alg.mul :=
  Subsingleton.elim _ _

/-- The original map is recovered as the internal unit. -/
theorem internal_unit :
    (Local.underlying S b).map (internal b f).alg.one = f.hom :=
  Subsingleton.elim _ _

/-- Descend an algebra in local modules by composing the two units. -/
def descend (D : Alg (S.Local b)) : Extension S where
  target := ⟨D.obj.obj, algebra ((unit_le S.alg).trans (unit_le D.alg))
    (congrArg Local.obj (idem D.alg)).le⟩
  inclusion := Ordered.hom _ _ (unit_le D.alg)

/-- Ordered algebra extensions classify algebras in the first condensation. -/
def algebraEquiv (S : Alg P) (b : Braiding (gray P)) : Alg (S.Local b) ≃ Extension S where
  toFun := descend b
  invFun D := internal b D.inclusion
  left_inv _ := eq_of_obj (Local.ext rfl)
  right_inv _ := Extension.ext rfl

/-- Forget the intermediate `S`-action. The inverse first restricts
along `f`, then equips that module with the original `T`-action. -/
def successive :
    (internal b f).Local (Local.braiding S b) ≃o T.Local b where
  toFun x := Local.ofFixed T b x.obj.obj (congrArg Local.obj x.fixedRight)
  invFun y := Local.ofFixed _ _
    (Local.ofFixed S b y.obj (restrict_fixed f y.fixedRight)) (Local.ext y.fixedRight)
  left_inv _ := Local.ext (Local.ext rfl)
  right_inv _ := Local.ext rfl
  map_rel_iff' := Iff.rfl

/-- Successive condensation preserves both tensor and all crossing
coherences. -/
def successiveBraided :
    StrictBraidedEquivalence (Local.braiding (internal b f) (Local.braiding S b))
      (Local.braiding T b) :=
  Thin.bundle (liftEquivalence (successive b f))
    (lift_strictBraided _ (Local.ext rfl) (fun _ _ => Local.ext rfl) _ _)

/-- Free induction through both steps is direct induction. -/
theorem successive_free (x : P) :
    successive b f (Local.free (internal b f) (Local.braiding S b) (Local.free S b x)) =
      Local.free T b x := by
  apply Local.ext
  change x * S.obj * T.obj = x * T.obj
  have h : S.obj * T.obj = T.obj := (internal b f).obj.fixedLeft
  rw [mul_assoc,h]

/-- The compatibility is strict on the full induction pseudofunctors. -/
theorem successive_induction :
    ((Local.induction S b).comp
      (Local.induction (internal b f) (Local.braiding S b))).comp
        (successiveBraided b f).equiv.functor = Local.induction T b :=
  pseudofunctor_ext_of_thin fun x => LocallyDiscrete.ext (successive_free b f x.as)

end CatLib.TwoCategory.Gray.Ordered.Alg
