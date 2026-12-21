/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:49:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.Universal
public import CatLib.CategoryTheory.Abelian.Topologizing.Transformations

/-! # A local section of a balanced pairing

On one summand a fixed object U splits both inputs to the extension problem.
For graded actions, S and R are left multiplication by V with U ⊗ V ≅ 𝟙.
There is no requirement on the reverse product.
-/
@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory Category Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M N P D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [Category* D] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {T : BalancedBifunctor C M N P} {L : ObjectProperty M} {Q : ObjectProperty P}

structure Splitting (T : BalancedBifunctor C M N P) (L : ObjectProperty M)
    (Q : ObjectProperty P) where
  U : M
  S : L.FullSubcategory ⥤ C
  R : Q.FullSubcategory ⥤ N
  closed : ∀ {m}, L m → ∀ c : C, L (m ⊙ᵣ c)
  act : ∀ {m}, L m → ∀ n : N, Q (T.toFunctor.obj (m,n))
  z : L.ι ≅ S ⋙ MonoidalRightAction.actionLeft C U
  v : Q.ι ≅ R ⋙ T.second U
  τ : ∀ {m} (a : L m) (c : C), S.obj ⟨_,closed a c⟩ ≅ S.obj ⟨m,a⟩ ⊗ c
  z_tensor : ∀ {m} (a : L m) c,
    z.hom.app ⟨_,closed a c⟩ ≫ (U ⊴ᵣ (τ a c).hom) ≫ (αᵣ U (S.obj ⟨m,a⟩) c).hom =
      (z.hom.app ⟨m,a⟩ ⊵ᵣ c)
  w : ∀ {m} (a : L m) (n : N), S.obj ⟨m,a⟩ ⊙ₗ n ≅ R.obj ⟨_,act a n⟩
  natural : ∀ {m p} (a : L m) (b : L p) (f : m ⟶ p) {n q : N} (g : n ⟶ q),
    (S.map (L.homMk (X := ⟨m,a⟩) (Y := ⟨p,b⟩) f) ⊙ₗₘ g) ≫ (w b q).hom =
    (w a n).hom ≫ R.map (Q.homMk (T.toFunctor.map (f ×ₘ g)))
  assoc : ∀ {m} (a : L m) c n,
    (w (closed a c) n).hom ≫ R.map (Q.homMk (T.balance m c n).hom) =
      ((τ a c).hom ⊵ₗ n) ≫ (αₗ (S.obj ⟨m,a⟩) c n).hom ≫ (w a (c ⊙ₗ n)).hom
  triangle : ∀ {m} (a : L m) n,
    (T.first n).map (z.hom.app ⟨m,a⟩) ≫ (T.balance U (S.obj ⟨m,a⟩) n).hom ≫
      (T.second U).map (w a n).hom = v.hom.app ⟨_,act a n⟩

namespace Splitting
variable (s : Splitting T L Q) {m p : M} (a : L m) (b : L p)
    (B : BalancedBifunctor C M N D)

def localIso (n : N) : B.toFunctor.obj (m,n) ≅
    (B.second s.U).obj (s.R.obj ⟨_,s.act a n⟩) :=
  (B.first n).mapIso (s.z.app ⟨m,a⟩) ≪≫ B.balance s.U (s.S.obj ⟨m,a⟩) n ≪≫
    (B.second s.U).mapIso (s.w a n)

end Splitting
end CatLib.BalancedBifunctor
