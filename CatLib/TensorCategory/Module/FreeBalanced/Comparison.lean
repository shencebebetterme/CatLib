/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:51:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.LocalComparison

/-! # Identifying the restriction of a glued functor on one summand -/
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

namespace Splitting
variable (s : Splitting T L Q) {m p : M} (a : L m) (b : L p)
    (B : BalancedBifunctor C M N D)

variable {F : P ⥤ D} (e : s.R ⋙ B.second s.U ≅ Q.ι ⋙ F)

def compare (n : N) : B.toFunctor.obj (m,n) ≅ (T.postcompose F).toFunctor.obj (m,n) :=
  s.localIso a B n ≪≫ e.app ⟨_,s.act a n⟩

theorem compare_natural (f : m ⟶ p) {n q : N} (g : n ⟶ q) :
    B.toFunctor.map (f ×ₘ g) ≫ (s.compare b B e q).hom =
      (s.compare a B e n).hom ≫ (T.postcompose F).toFunctor.map (f ×ₘ g) := by
  simp only [compare,Iso.trans_hom,Iso.app_hom,Category.assoc]
  rw [s.local_natural_assoc a b]
  exact congrArg ((s.localIso a B n).hom ≫ ·)
    (e.hom.naturality (Q.homMk (X := ⟨_,s.act a n⟩) (Y := ⟨_,s.act b q⟩)
      (T.toFunctor.map (f ×ₘ g))))

theorem compare_balance (c : C) (n : N) :
    (B.balance m c n).hom ≫ (s.compare a B e (c ⊙ₗ n)).hom =
      (s.compare (s.closed a c) B e n).hom ≫ ((T.postcompose F).balance m c n).hom := by
  simp only [compare,Iso.trans_hom,Iso.app_hom,Category.assoc]
  rw [← Category.assoc,s.local_balance a,Category.assoc]
  exact congrArg ((s.localIso (s.closed a c) B n).hom ≫ ·)
    (e.hom.naturality (Q.homMk (X := ⟨_,s.act (s.closed a c) n⟩)
      (Y := ⟨_,s.act a (c ⊙ₗ n)⟩) (T.balance m c n).hom))

def firstIso (n : N) : L.ι ⋙ B.first n ≅ L.ι ⋙ (T.postcompose F).first n :=
  NatIso.ofComponents (fun x => s.compare x.property B e n) (fun {x y} f =>
    s.compare_natural x.property y.property B e f.hom (𝟙 n))

end Splitting
end CatLib.BalancedBifunctor
