/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:13:59 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DelignePairLift
public import CatLib.CategoryTheory.Monoidal.DeligneTensorator

/-! # Deligne descent for families of right exact endofunctors

Evaluate in the module category before applying the Deligne universal
property. This avoids assuming the endofunctor category is rigid or has
the same universes as the module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct.EndFamily

open CategoryTheory Limits MonoidalCategory Functor
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    (T : DeligneTensorProduct.{v,u} k C D P)
local notation "A" => RightExactLinearFunctor k M M
local notation "J" => T.tensor.obj

/-- Pointwise right exactness and linearity in the acting variable. -/
def Rex (F : P ⥤ A) : Prop :=
  ∀ m : M, rightExactLinear k P M (F ⋙ (rightExactLinear k M M).ι ⋙ (evaluation M M).obj m)

variable {F G : P ⥤ RightExactLinearFunctor k M M}

theorem Rex.left (h : Rex F) (x : A) : Rex (F ⋙ tensorLeft x) :=
  fun m => rightExactLinear_comp k M
    (F := F ⋙ (rightExactLinear k M M).ι ⋙ (evaluation M M).obj m) (G := x.obj) (h m) x.property

theorem Rex.right (h : Rex F) (x : A) : Rex (F ⋙ tensorRight x) :=
  fun m => h (x.obj.obj m)

theorem Rex.pre (h : Rex F) (G : P ⥤ P) [PreservesFiniteColimits G] [G.Linear k] : Rex (G ⋙ F) :=
  fun m => rightExactLinear_comp k M
    (F := G) ⟨inferInstanceAs (PreservesFiniteColimits G), inferInstance⟩ (h m)


/-- Transformations between such families are detected on exterior products. -/
theorem hom_ext (hF : Rex F) (hG : Rex G) {a b : F ⟶ G}
    (eq : ∀ x, a.app ((J).obj x) = b.app ((J).obj x)) : a = b := by
  refine NatTrans.ext (funext fun p => ?_)
  apply ObjectProperty.hom_ext
  ext m
  let R := (rightExactLinear k M M).ι ⋙ (evaluation M M).obj m
  have e : whiskerRight a R = whiskerRight b R :=
    T.hom_ext (hF m) (hG m) (fun x => congrArg R.map (eq x))
  exact NatTrans.congr_app e p

/-- The two-variable condition for pointwise right exact families. -/
def Bil (S : P ⥤ P ⥤ A) : Prop := (∀ x, Rex (S.obj x)) ∧ (∀ y, Rex (S.flip.obj y))

/-- Evaluate a two-variable family at a fixed object. -/
abbrev atObj (k : Type*) [Field k] [Linear k M] (m : M) :=
  (postcompose₂ (C₁ := P) (C₂ := P)).obj
    ((rightExactLinear k M M).ι ⋙ (evaluation M M).obj m)

variable {S U : P ⥤ P ⥤ RightExactLinearFunctor k M M} (s : Bil S) (t : Bil U)

theorem Bil.eval (s : Bil S) (m : M) : IsRightExactBilinear (k := k) ((atObj k m).obj S) :=
  ⟨fun x => s.1 x m, fun y => s.2 y m⟩

include s t in
theorem hom₂_ext {a b : S ⟶ U}
    (eq : ∀ x y, (a.app ((J).obj x)).app ((J).obj y) =
      (b.app ((J).obj x)).app ((J).obj y)) : a = b := by
  refine NatTrans.ext (funext fun p => NatTrans.ext (funext fun q => ?_))
  apply ObjectProperty.hom_ext
  ext m
  have e : (atObj k m).map a = (atObj k m).map b :=
    T.hom₂_ext (s.eval m) (t.eval m) (fun x y => congrArg (fun f => f.hom.app m) (eq x y))
  exact NatTrans.congr_app (NatTrans.congr_app e p) q

/-- Restrict both parameters to pure pairs. -/
abbrev restriction (S : P ⥤ P ⥤ A) :=
  (((whiskeringLeft₂ A).obj (J)).obj (J)).obj S

/-- Extend at a single module object. -/
def atExtension (a : restriction T S ⟶ restriction T U) (m : M) :=
  T.extend₂Hom (s.eval m) (t.eval m) ((atObj k m).map a)

@[simp] theorem atExtension_app (a : restriction T S ⟶ restriction T U) (m : M) (x y : C × D) :
    ((atExtension T s t a m).app ((J).obj x)).app ((J).obj y) = ((a.app x).app y).hom.app m :=
  T.extend₂Hom_app_app _ _ _ _ _

include s t in
theorem natural (a : restriction T S ⟶ restriction T U) {m n : M} (g : m ⟶ n) (p q : P) :
    ((S.obj p).obj q).obj.map g ≫ ((atExtension T s t a n).app p).app q =
      ((atExtension T s t a m).app p).app q ≫ ((U.obj p).obj q).obj.map g := by
  let e := whiskerLeft (rightExactLinear k M M).ι ((evaluation M M).map g)
  have h : (postcompose₂.map e).app S ≫ atExtension T s t a n =
      atExtension T s t a m ≫ (postcompose₂.map e).app U := by
    apply T.hom₂_ext (s.eval m) (t.eval n)
    intro x y
    simp only [NatTrans.comp_app, atExtension_app]
    exact ((a.app x).app y).hom.naturality g
  exact NatTrans.congr_app (NatTrans.congr_app h p) q

/-- The extension is natural simultaneously in both parameters and the module object. -/
def extend (a : restriction T S ⟶ restriction T U) : S ⟶ U where
  app p := {
    app q := ObjectProperty.homMk {
      app m := ((atExtension T s t a m).app p).app q
      naturality _ _ g := natural T s t a g p q }
    naturality _ _ f := by
      apply ObjectProperty.hom_ext
      ext m
      exact ((atExtension T s t a m).app p).naturality f }
  naturality _ _ f := by
    refine NatTrans.ext (funext fun q => ?_)
    apply ObjectProperty.hom_ext
    ext m
    exact NatTrans.congr_app ((atExtension T s t a m).naturality f) q

@[simp] theorem extend_app (a : restriction T S ⟶ restriction T U) (x y : C × D) :
    ((extend T s t a).app ((J).obj x)).app ((J).obj y) = (a.app x).app y := by
  apply ObjectProperty.hom_ext
  ext m
  exact atExtension_app T s t a m x y

/-- An isomorphism on pure pairs extends to an isomorphism of families. -/
def extendIso (a : restriction T S ≅ restriction T U) : S ≅ U where
  hom := extend T s t a.hom
  inv := extend T t s a.inv
  hom_inv_id := hom₂_ext T s s (fun x y => by simp)
  inv_hom_id := hom₂_ext T t t (fun x y => by simp)

theorem hom₃_ext {S U : P ⥤ P ⥤ P ⥤ A}
    (sb : ∀ x, Bil (S.obj x)) (ub : ∀ x, Bil (U.obj x))
    (sl : ∀ y z, Rex ((S ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z))
    (ul : ∀ y z, Rex ((U ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z))
    {a b : S ⟶ U} (eq : ∀ x y z, (((a.app ((J).obj x)).app ((J).obj y)).app ((J).obj z)) =
      (((b.app ((J).obj x)).app ((J).obj y)).app ((J).obj z))) : a = b := by
  refine NatTrans.ext (funext fun x => ?_)
  apply hom₂_ext T (sb x) (ub x)
  intro y z
  let v := (evaluation P (P ⥤ A)).obj ((J).obj y)
  let w := (evaluation P A).obj ((J).obj z)
  have h : whiskerRight (whiskerRight a v) w = whiskerRight (whiskerRight b v) w :=
    hom_ext T (sl _ _) (ul _ _) (fun t => eq t y z)
  exact NatTrans.congr_app h x

end CatLib.DeligneTensorProduct.EndFamily
