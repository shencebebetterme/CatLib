/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:33:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationDescent

/-! # Generators for iterated balanced tensor products

To index pure tensors, keep a family `J : I → M` with specified generating
arrows in `M` and isomorphisms for the two outer actions. Adjoining a new
factor `N` with `T : M ⊠_D N ≃ P` adds the ordinary arrows in `N` and the
balancing moves `T(m · d,n) ≅ T(m,d · n)` to the previous arrows.

See Douglas, Schommer-Pries and Snyder, *The balanced tensor product of
module categories*, §3, and Etingof, Nikshych and Ostrik, *Fusion categories
and homotopy theory*, §§3 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

/-- A family of bimodule objects with specified arrows. The isomorphisms
`X · J(i) ≅ J(X · i)` and `J(i) · Y ≅ J(i · Y)` describe reindexing.
The index type need not be a category. -/
structure BalancedGenerators (C D I M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M] where
  obj : I → M
  arrow : ∀ i j, (obj i ⟶ obj j) → Prop
  left : C → I → I
  right : I → D → I
  leftIso (X : C) (i : I) : X ⊙ₗ obj i ≅ obj (left X i)
  rightIso (i : I) (Y : D) : obj i ⊙ᵣ Y ≅ obj (right i Y)

namespace BalancedGenerators
variable {C D I : Type*} {M : Type u} [Category* C] [Category* D] [Category.{v} M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    (J : BalancedGenerators C D I M)

/-- For one factor all objects and arrows serve as generators. -/
def single (C D M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalRightAction D M] :
    BalancedGenerators C D M M where
  obj := id
  arrow _ _ _ := True
  left X m := X ⊙ₗ m
  right m Y := m ⊙ᵣ Y
  leftIso _ _ := Iso.refl _
  rightIso _ _ := Iso.refl _

/-- Restriction to the generators is fully faithful on right-exact linear
functors. Compatibility is tested only on the specified arrows. -/
structure IsDense (k : Type*) [Field k] [Abelian M] [Linear k M] : Prop where
  ext {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {F G : M ⥤ A} (hF : rightExactLinear k M A F) (hG : rightExactLinear k M A G)
    {s t : F ⟶ G} (h : ∀ i, s.app (J.obj i) = t.app (J.obj i)) : s = t
  lift {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {F G : M ⥤ A} (hF : rightExactLinear k M A F) (hG : rightExactLinear k M A G)
    (a : ∀ i, F.obj (J.obj i) ⟶ G.obj (J.obj i))
    (h : ∀ i j f, J.arrow i j f → F.map f ≫ a j = a i ≫ G.map f) :
    ∃ t : F ⟶ G, ∀ i, t.app (J.obj i) = a i

/-- With one factor, compatibility with all arrows is exactly naturality. -/
theorem single_isDense (k : Type*) [Field k] [Abelian M] [Linear k M] :
    (single C D M).IsDense k where
  ext _ _ := by intro s t h; exact NatTrans.ext (funext h)
  lift _ _ a h := ⟨⟨a, fun i j f => h i j f trivial⟩, fun _ => rfl⟩

variable {E N P : Type*} [Category* E] [MonoidalCategory E] [Category* N] [Category* P]
    [MonoidalLeftAction D N] [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    {B : BalancedBifunctor D M N P} (A : B.OuterActions C E)

/-- The isomorphism shifting the middle action from the last previous
factor to the new factor, `T(J(i · d),n) ≅ T(J(i),d · n)`. -/
def shift (B : BalancedBifunctor D M N P) (i : I) (d : D) (n : N) :
    B.toFunctor.obj (J.obj (J.right i d),n) ≅ B.toFunctor.obj (J.obj i,d ⊙ₗ n) :=
  (B.first n).mapIso (J.rightIso i d).symm ≪≫ B.balance (J.obj i) d n

/-- Generating arrows for the enlarged family are the old arrows tensored
with `𝟙 n`, the arrows in `N`, and one new balancing move. -/
inductive MulArrow (B : BalancedBifunctor D M N P) :
    ∀ i j : I × N, (B.toFunctor.obj (J.obj i.1,i.2) ⟶ B.toFunctor.obj (J.obj j.1,j.2)) → Prop
  | first (i j : I) (f : J.obj i ⟶ J.obj j) (h : J.arrow i j f) (n : N) :
    MulArrow B (i,n) (j,n) ((B.first n).map f)
  | second (i : I) {n n' : N} (f : n ⟶ n') :
    MulArrow B (i,n) (i,n') ((B.second (J.obj i)).map f)
  | balance (i : I) (d : D) (n : N) :
    MulArrow B (J.right i d,n) (i,d ⊙ₗ n) (J.shift B i d n).hom

/-- Adjoin a new factor to the right of a left-associated product. -/
def mul : BalancedGenerators C E (I × N) P where
  obj i := B.toFunctor.obj (J.obj i.1,i.2)
  arrow := J.MulArrow B
  left X i := (J.left X i.1,i.2)
  right i Y := (i.1,i.2 ⊙ᵣ Y)
  leftIso X i := A.leftIso X (J.obj i.1) i.2 ≪≫ (B.first i.2).mapIso (J.leftIso X i.1)
  rightIso i Y := A.rightIso (J.obj i.1) i.2 Y

end BalancedGenerators

namespace BalancedBifunctor
variable {D M N P : Type*} [Category* D] [MonoidalCategory D] [Category* M] [Category* N]
    [Category* P] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    (B : BalancedBifunctor D M N P)

/-- An arrow `n ⟶ n'` acts naturally on the slices `B(−,n) ⟶ B(−,n')`. -/
def firstMap {n n' : N} (g : n ⟶ n') : B.first n ⟶ B.first n' where
  app m := (B.second m).map g
  naturality m m' f := by
    change B.toFunctor.map (f ×ₘ 𝟙 _) ≫ B.toFunctor.map (𝟙 _ ×ₘ g) =
      B.toFunctor.map (𝟙 _ ×ₘ g) ≫ B.toFunctor.map (f ×ₘ 𝟙 _)
    rw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
    exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (by simp))

/-- The balancing map `B(− · d,n) ⟶ B(−,d · n)` as a natural transformation. -/
def balanceMap (d : D) (n : N) :
    MonoidalRightAction.actionRight M d ⋙ B.first n ⟶ B.first (d ⊙ₗ n) where
  app m := (B.balance m d n).hom
  naturality m m' f := by
    simpa using B.naturality f (𝟙 d) (𝟙 n)

end BalancedBifunctor
end CatLib
