/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:21:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardReassociationTorsor
public import CatLib.FusionCategory.Morita.BalancedAutomorphism

/-! # All balanced tensorators on fixed Picard products

A tensorator of the identity on the pieces has components
`J(g,h) : M(g,h) ≅ M(g,h)` in the category of balanced functors and
commutes with both outer lineators. Schur's lemma identifies every such
family with a unique two-cochain. Consequently the equivalence relation
defining the `H³(G,kˣ)` torsor tests exactly for the existence of a
balanced tensorator between the two actual systems of associators.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8 on equivalences fixing the products.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)

/-- Balanced natural automorphisms of every product bifunctor, respecting
the two outer actions. The associativity square is `Intertwines` below. -/
structure BalancedTensorator where
  iso (g h : G) : (P.product g h).tensor.obj ≅ (P.product g h).tensor.obj
  left (g h : G) (c : B) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    ((P.product g h).outer.leftIso c m n).hom ≫ (iso g h).hom.hom.app (c ⊙ₗ m,n) =
      c ⊴ₗ (iso g h).hom.hom.app (m,n) ≫ ((P.product g h).outer.leftIso c m n).hom
  right (g h : G) (m : (P.piece g).carrier) (n : (P.piece h).carrier) (c : B) :
    ((P.product g h).outer.rightIso m n c).hom ≫ (iso g h).hom.hom.app (m,n ⊙ᵣ c) =
      (iso g h).hom.hom.app (m,n) ⊵ᵣ c ≫ ((P.product g h).outer.rightIso m n c).hom

namespace BalancedTensorator

/-- Realize any two-cochain as an actual balanced bimodule automorphism. -/
def scalar (q : G → G → kˣ) : P.BalancedTensorator where
  iso g h := BalancedBifunctor.isoMk (scaleNatIso (q g h) (Iso.refl _)) (by
    intro m c n
    let f := ((P.product g h).tensor.obj.balance m c n).hom
    change f ≫ (q g h • 𝟙 _) = (q g h • 𝟙 _) ≫ f
    rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp])
  left g h c m n := by
    let f := ((P.product g h).outer.leftIso c m n).hom
    let F := MonoidalLeftAction.actionLeft (P.piece (g*h)).carrier c
    let : F.Linear k := ((P.piece (g*h)).leftBy c).2
    change f ≫ (q g h • 𝟙 _) = F.map (q g h • 𝟙 _) ≫ f
    rw [F.map_units_smul, F.map_id, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.comp_id, Category.id_comp]
  right g h m n c := by
    let f := ((P.product g h).outer.rightIso m n c).hom
    let F := MonoidalRightAction.actionRight (P.piece (g*h)).carrier c
    let : F.Linear k := ((P.piece (g*h)).rightBy c).2
    change f ≫ (q g h • 𝟙 _) = F.map (q g h • 𝟙 _) ≫ f
    rw [F.map_units_smul, F.map_id, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.comp_id, Category.id_comp]

theorem scalar_app (q : G → G → kˣ) (g h : G) (i) :
    ((scalar P q).iso g h).hom.hom.app i = q g h • 𝟙 _ := rfl

variable {P} (J : P.BalancedTensorator)

@[ext] theorem ext {J K : P.BalancedTensorator} (e : ∀ g h, J.iso g h = K.iso g h) :
    J = K := by
  have he : J.iso = K.iso := funext fun g => funext (e g)
  cases J
  cases K
  congr

/-- Scalar tensorators are detected by evaluating at a pair of nonzero objects. -/
theorem scalar_injective : Function.Injective (scalar P) := by
  intro p q e
  funext g h
  obtain ⟨m,hm⟩ := P.exists_nonzero g
  obtain ⟨n,hn⟩ := P.exists_nonzero h
  have ne := mt (IsZero.iff_id_eq_zero _).mpr (P.not_isZero hm hn)
  have w := congrArg (fun J : P.BalancedTensorator => (J.iso g h).hom.hom.app (m,n)) e
  rw [scalar_app, scalar_app] at w
  exact Units.ext (smul_left_injective k ne w)

/-- No scalar condition is imposed on `J`. It follows from universality
of the products and the module Schur lemma for the pieces. -/
theorem existsUnique_scalar : ∃! q, scalar P q = J := by
  choose q hq using fun g h =>
    (P.product g h).aut_scalar (P.hasInverse _) (J.iso g h) (J.left g h)
  have e : scalar P q = J := by
    apply ext
    intro g h
    apply Iso.ext
    apply BalancedBifunctor.Hom.ext
    apply NatTrans.ext
    exact funext fun i => (hq g h i.1 i.2).symm
  exact ⟨q,e,fun _ h => scalar_injective (h.trans e.symm)⟩

/-- Two-cochains parametrize all balanced tensorators before imposing
the associativity diagram. -/
def equiv (P : PicardMultiplication k G B) : (G → G → kˣ) ≃ P.BalancedTensorator :=
  Equiv.ofBijective (scalar P) ⟨scalar_injective, fun J => J.existsUnique_scalar.exists⟩

/-- Apply the actual tensorator in the correct tagged component. -/
def app (X Y : P.Homogeneous) : P.products.obj X Y ⟶ P.products.obj X Y :=
  (P.tag (X.degree * Y.degree)).map ((J.iso X.degree Y.degree).hom.hom.app (X.obj,Y.obj))

/-- The associativity square of the identity functor with tensorator `J`,
written directly on the homogeneous category. -/
def Intertwines (a b : P.Reassociation) : Prop :=
  let A := (P.comparisons a).reassociation
  ∀ X Y Z, A.right (J.app X Y) Z ≫ J.app (A.tensor X Y) Z ≫ A.α X Y Z =
    (P.comparisons b).reassociation.α X Y Z ≫ A.left X (J.app Y Z) ≫ J.app X (A.tensor Y Z)

theorem scalar_app_homogeneous (q : G → G → kˣ) (X Y : P.Homogeneous) :
    (scalar P q).app X Y = q X.degree Y.degree • 𝟙 _ := by
  rw [app, scalar_app, Functor.map_units_smul, CategoryTheory.Functor.map_id]
  rfl

theorem scalar_app_eq (a : P.Reassociation) (q : G → G → kˣ) (X Y : P.Homogeneous) :
    (scalar P q).app X Y = (P.homogeneousGrading a).tensorator q X Y :=
  scalar_app_homogeneous q X Y

instance (X Y : P.Homogeneous) : IsIso (J.app X Y) := by
  let e := BalancedBifunctor.forget.mapIso (J.iso X.degree Y.degree)
  exact ((P.tag (X.degree * Y.degree)).mapIso (e.app (X.obj,Y.obj))).isIso_hom

@[reassoc] theorem naturality {X X' Y Y' : P.Homogeneous} (f : X ⟶ X') (g : Y ⟶ Y') :
    P.products.map f g ≫ J.app X' Y' = J.app X Y ≫ P.products.map f g := by
  obtain ⟨q,rfl,_⟩ := J.existsUnique_scalar
  by_cases hx : X.degree = X'.degree
  · by_cases hy : Y.degree = Y'.degree
    · rw [scalar_app_homogeneous, scalar_app_homogeneous, hx, hy,
        Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp]
    · rw [OrthogonalSum.orthogonal g hy]; simp
  · rw [OrthogonalSum.orthogonal f hx]; simp

/-- The balanced family gives a single natural automorphism of the entire
homogeneous tensor bifunctor, including off-diagonal morphisms. -/
def totalIso : P.products.total ≅ P.products.total :=
  NatIso.ofComponents (fun i => asIso (J.app i.1 i.2)) (fun f => J.naturality f.1 f.2)

theorem scalar_intertwines_iff (a b : P.Reassociation) (q : G → G → kˣ) :
    (scalar P q).Intertwines a b ↔ P.TensoratorCommutes a b q := by
  simp only [Intertwines, TensoratorCommutes, scalar_app_eq a]

end BalancedTensorator

/-- On fixed products, isomorphism of two actual associators is equivalent
to the existence of an arbitrary balanced bimodule tensorator making the
associativity diagram commute. -/
theorem CoherentReassociation.classOf_eq_iff_balanced {P : PicardMultiplication k G B}
    (a b : P.CoherentReassociation) :
    a.classOf = b.classOf ↔ ∃ J : P.BalancedTensorator, J.Intertwines a.val b.val := by
  rw [CoherentReassociation.classOf_eq_iff]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨BalancedTensorator.scalar P q, (BalancedTensorator.scalar_intertwines_iff _ _ q).mpr h⟩
  · rintro ⟨J,h⟩
    obtain ⟨q,rfl,_⟩ := J.existsUnique_scalar
    exact ⟨q,(BalancedTensorator.scalar_intertwines_iff _ _ q).mp h⟩

end CatLib.PicardMultiplication
