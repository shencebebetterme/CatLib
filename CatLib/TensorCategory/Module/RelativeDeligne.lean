/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:16:37 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-! # Balanced bifunctors and the relative Deligne product

A balancing moves an acting object across the two variables. Its unit and
associativity diagrams express coherence with both module actions. The
relative product represents these bifunctors and their balanced transformations.
See Douglas–Schommer-Pries–Snyder, *The balanced tensor product of module
categories*, Definitions 3.1–3.2 (arXiv:1406.4204).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
universe vE uE
variable (C M N E : Type*) [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [Category* E] [MonoidalRightAction C M] [MonoidalLeftAction C N]

/-- A bifunctor with coherent comparisons `B(m·x,n) ≅ B(m,x·n)`. -/
structure BalancedBifunctor where
  /-- The functor acts on a pair of objects and a pair of maps. -/
  toFunctor : M × N ⥤ E
  /-- Moving `x` from the right action on `m` to the left action on `n`. -/
  balance (m : M) (x : C) (n : N) :
    toFunctor.obj (m ⊙ᵣ x, n) ≅ toFunctor.obj (m, x ⊙ₗ n)
  naturality {m m' : M} {x x' : C} {n n' : N} (f : m ⟶ m') (g : x ⟶ x') (h : n ⟶ n') :
    toFunctor.map ((f ⊙ᵣₘ g) ×ₘ h) ≫ (balance m' x' n').hom =
      (balance m x n).hom ≫ toFunctor.map (f ×ₘ (g ⊙ₗₘ h))
  /-- Moving `xy` at once agrees with moving `y` and then `x`. -/
  associativity (m : M) (x y : C) (n : N) :
    toFunctor.map ((αᵣ m x y).hom ×ₘ 𝟙 n) ≫ (balance (m ⊙ᵣ x) y n).hom ≫
      (balance m x (y ⊙ₗ n)).hom =
    (balance m (x ⊗ y) n).hom ≫ toFunctor.map (𝟙 m ×ₘ (αₗ x y n).hom)
  /-- Moving the unit agrees with both action unitors. -/
  unit (m : M) (n : N) :
    (balance m (𝟙_ C) n).hom ≫ toFunctor.map (𝟙 m ×ₘ (λₗ[C] n).hom) =
      toFunctor.map ((ρᵣ[C] m).hom ×ₘ 𝟙 n)

namespace BalancedBifunctor
variable {C M N E}

/-- A transformation `a : B → D` commutes with moving every acting object. -/
structure Hom (B D : BalancedBifunctor C M N E) where
  hom : B.toFunctor ⟶ D.toFunctor
  comm (m : M) (x : C) (n : N) :
    (B.balance m x n).hom ≫ hom.app (m,x ⊙ₗ n) =
      hom.app (m ⊙ᵣ x,n) ≫ (D.balance m x n).hom

@[ext] theorem Hom.ext {B D : BalancedBifunctor C M N E} {a b : Hom B D}
    (eq : a.hom = b.hom) : a = b := by cases a; cases b; congr

instance : Category (BalancedBifunctor C M N E) where
  Hom := Hom
  id B := ⟨𝟙 _, by intros; simp⟩
  comp a b := ⟨a.hom ≫ b.hom, by
    intro m x n
    simp only [NatTrans.comp_app, ← Category.assoc, a.comm]
    rw [Category.assoc, b.comm, Category.assoc]⟩

/-- Forget the balancing `B(m·X,n) ≅ B(m,X·n)`, retaining the bifunctor
and every component of a balanced transformation. -/
def forget : BalancedBifunctor C M N E ⥤ (M × N ⥤ E) where
  obj B := B.toFunctor
  map a := a.hom

instance : (forget (C := C) (M := M) (N := N) (E := E)).Faithful where
  map_injective := Hom.ext

/-- A natural isomorphism of the underlying bifunctors which commutes with
balancing is an isomorphism in the balanced functor category. -/
def isoMk {B D : BalancedBifunctor C M N E} (e : B.toFunctor ≅ D.toFunctor)
    (w : ∀ m x n, (B.balance m x n).hom ≫ e.hom.app (m,x ⊙ₗ n) =
      e.hom.app (m ⊙ᵣ x,n) ≫ (D.balance m x n).hom) : B ≅ D where
  hom := ⟨e.hom, w⟩
  inv := ⟨e.inv, fun m x n => by
    apply (cancel_mono (e.hom.app (m,x ⊙ₗ n))).mp
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc, w, Iso.inv_hom_id_app_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

variable {D : Type*} [Category* D]

/-- Postcomposition sends a comparison `b` to `F(b)`. -/
def postcompose (B : BalancedBifunctor C M N E) (F : E ⥤ D) : BalancedBifunctor C M N D where
  toFunctor := B.toFunctor ⋙ F
  balance m x n := F.mapIso (B.balance m x n)
  naturality f g h := by simp only [Functor.comp_map, Functor.mapIso_hom, ← F.map_comp, B.naturality]
  associativity m x y n := by
    simp only [Functor.comp_map, Functor.mapIso_hom, ← F.map_comp, B.associativity]
  unit m n := by simp only [Functor.comp_map, Functor.mapIso_hom, ← F.map_comp, B.unit]

/-- The restriction functor includes all transformations compatible with balancing. -/
def restrict (B : BalancedBifunctor C M N E) (D : Type*) [Category* D] :
    (E ⥤ D) ⥤ BalancedBifunctor C M N D where
  obj := B.postcompose
  map a := ⟨Functor.whiskerLeft B.toFunctor a, fun m x n => a.naturality (B.balance m x n).hom⟩

end BalancedBifunctor

variable (k : Type*) [Field k] [Abelian M] [Abelian N] [Abelian E]
  [Linear k M] [Linear k N] [Linear k E]

/-- Right exactness and linearity are imposed separately on the two variables. -/
def rightExactBalanced : ObjectProperty (BalancedBifunctor C M N E) :=
  fun B => rightExactBilinear k M N E B.toFunctor

/-- Right-exact balanced functors and balance-preserving natural transformations. -/
abbrev RightExactBalancedFunctor := (rightExactBalanced C M N E k).FullSubcategory

variable {C M N} {P : Type*} [Category* P] [Abelian P] [Linear k P]

/-- Restrict a linear right-exact functor along the balanced exterior bifunctor. -/
def relativeDeligneRestriction (B : RightExactBalancedFunctor C M N P k) :
    RightExactLinearFunctor k P E ⥤ RightExactBalancedFunctor C M N E k :=
  (rightExactBalanced C M N E k).lift
    ((rightExactLinear k P E).ι ⋙ B.obj.restrict E) (fun F =>
      ⟨fun n => rightExactLinear_comp k E (F := Prod.sectL M n ⋙ B.obj.toFunctor) (G := F.obj)
          (B.property.1 n) F.property,
       fun m => rightExactLinear_comp k E (F := Prod.sectR m N ⋙ B.obj.toFunctor) (G := F.obj)
          (B.property.2 m) F.property⟩)

/-- A relative Deligne product `M ⊠_C N` represents balanced, separately
right-exact bilinear functors into every linear abelian target. -/
structure RelativeDeligneTensorProduct where
  tensor : RightExactBalancedFunctor C M N P k
  universal (D : Type uE) [Category.{vE} D] [Abelian D] [Linear k D] :
    (relativeDeligneRestriction D k tensor).IsEquivalence


namespace BalancedBifunctor
variable {C D M N P : Type*} [Category* C] [Category* D] [Category* M] [Category* N] [Category* P]
  [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]

/-- Applying `G` to components of a balanced transformation preserves its
balancing square, giving a functor on balanced bifunctor categories. -/
def postcomposition (G : P ⥤ D) : BalancedBifunctor C M N P ⥤ BalancedBifunctor C M N D where
  obj B := B.postcompose G
  map {B T} a := {
    hom := Functor.whiskerRight a.hom G
    comm m X n := by
      change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp, a.comm] }
  map_id B := Hom.ext (Functor.whiskerRight_id ..)
  map_comp a b := Hom.ext (Functor.whiskerRight_comp ..)

end BalancedBifunctor

namespace RelativeDeligneTensorProduct
universe vT uT
variable {k : Type*} [Field k] {C M N P : Type*}
  [Category* C] [MonoidalCategory C] [Category* M] [Category* N] [Category* P]
  [MonoidalRightAction C M] [MonoidalLeftAction C N] [Abelian M] [Abelian N] [Abelian P]
  [Linear k M] [Linear k N] [Linear k P]
  (T : RelativeDeligneTensorProduct.{vT,uT} (C := C) (M := M) (N := N) (P := P) k)
  {E : Type uT} [Category.{vT} E] [Abelian E] [Linear k E]

attribute [local instance] universal

/-- Extend a balanced bifunctor to a right-exact linear functor on `M ⊠_C N`. -/
def lift (B : RightExactBalancedFunctor C M N E k) : RightExactLinearFunctor k P E :=
  (relativeDeligneRestriction E k T.tensor).asEquivalence.inverse.obj B

/-- The extension comparison `T(m,n) ↦ B(m,n)` intertwines the chosen balancing. -/
def liftIso (B : RightExactBalancedFunctor C M N E k) :
    T.tensor.obj.postcompose (T.lift B).obj ≅ B.obj :=
  (rightExactBalanced C M N E k).ι.mapIso
    ((relativeDeligneRestriction E k T.tensor).asEquivalence.counitIso.app B)

/-- An isomorphism of balanced restrictions lifts to an isomorphism of functors. -/
def isoOfRestriction (F G : RightExactLinearFunctor k P E)
    (e : T.tensor.obj.postcompose F.obj ≅ T.tensor.obj.postcompose G.obj) : F.obj ≅ G.obj :=
  (rightExactLinear k P E).ι.mapIso ((relativeDeligneRestriction E k T.tensor).asEquivalence.fullyFaithfulFunctor.preimageIso
    (ObjectProperty.isoMk _ e))

variable {Q : Type uT} [Category.{vT} Q] [Abelian Q] [Linear k Q]
variable (S : RelativeDeligneTensorProduct.{vT,uT} (C := C) (M := M) (N := N) (P := Q) k)
  (U : RelativeDeligneTensorProduct.{vT,uT} (C := C) (M := M) (N := N) (P := E) k)

/-- The comparison functors between two models compose to the identity since
their balanced restrictions are isomorphic to the exterior product. -/
def comparisonCompositeIso : (S.lift U.tensor).obj ⋙ (U.lift S.tensor).obj ≅ 𝟭 Q := by
  let F := S.lift U.tensor
  let G := U.lift S.tensor
  let H : RightExactLinearFunctor k Q Q := ⟨F.obj ⋙ G.obj, rightExactLinear_comp k Q F.property G.property⟩
  let I : RightExactLinearFunctor k Q Q := ⟨𝟭 Q, inferInstanceAs (PreservesFiniteColimits (𝟭 Q)), inferInstance⟩
  apply S.isoOfRestriction H I
  exact (BalancedBifunctor.postcomposition G.obj).mapIso (S.liftIso U.tensor) ≪≫ U.liftIso S.tensor

/-- Any two realizations of the same relative Deligne product are linearly
equivalent through the extension of their balanced exterior bifunctors. -/
def comparison : Q ≌ E :=
  CategoryTheory.Equivalence.mk (S.lift U.tensor).obj (U.lift S.tensor).obj
    (S.comparisonCompositeIso U).symm (U.comparisonCompositeIso S)

instance : (S.comparison U).functor.Linear k := (S.lift U.tensor).property.2

/-- On an exterior product the comparison acts by the specified balanced
isomorphism `F(T(m,n)) ≅ T'(m,n)`. -/
def comparisonTensorIso : S.tensor.obj.postcompose (S.comparison U).functor ≅ U.tensor.obj :=
  S.liftIso U.tensor

end RelativeDeligneTensorProduct

end CatLib
