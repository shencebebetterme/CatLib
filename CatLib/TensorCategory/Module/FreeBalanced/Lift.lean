/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:51:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanced.LocalComparison

/-! # Recovery of natural transformations on a split summand -/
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

variable {F G : P ⥤ D} (u : T.postcompose F ⟶ T.postcompose G)

def lift : Q.ι ⋙ F ⟶ Q.ι ⋙ G :=
  Functor.whiskerRight s.v.hom F ≫
    Functor.whiskerLeft s.R (Functor.whiskerLeft (Prod.sectR s.U N) u.hom) ≫
    Functor.whiskerRight s.v.inv G

theorem lift_eq (n : N) :
    (s.lift u).app ⟨_,s.act a n⟩ = u.hom.app (m,n) := by
  let x : Q.FullSubcategory := ⟨_,s.act a n⟩
  change F.map (s.v.hom.app x) ≫ u.hom.app (s.U,s.R.obj x) ≫ G.map (s.v.inv.app x) = _
  apply (cancel_mono (G.map (s.v.hom.app x))).mp
  erw [Category.assoc,Category.assoc,← G.map_comp,Iso.inv_hom_id_app,G.map_id,comp_id]
  have t : s.v.hom.app x = _ := (s.triangle a n).symm
  rw [t,F.map_comp,F.map_comp,G.map_comp,G.map_comp]
  have h (y z : M × N) (f : y ⟶ z) :
      F.map (T.toFunctor.map f) ≫ u.hom.app z = u.hom.app y ≫ G.map (T.toFunctor.map f) :=
    u.hom.naturality f
  have b (r : M) (c : C) :
      F.map (T.balance r c n).hom ≫ u.hom.app (r,c ⊙ₗ n) =
        u.hom.app (r ⊙ᵣ c,n) ≫ G.map (T.balance r c n).hom := u.comm r c n
  simp only [Category.assoc]
  erw [h _ _ (𝟙 s.U ×ₘ (s.w a n).hom),reassoc_of% b,
    reassoc_of% h _ _ (s.z.hom.app ⟨m,a⟩ ×ₘ 𝟙 n)]
  rfl

include s in
theorem detect {u v : F ⟶ G} (t : ∀ m n,
    u.app (T.toFunctor.obj (m,n)) = v.app (T.toFunctor.obj (m,n))) {x : P} (a : Q x) :
    u.app x = v.app x := by
  let y : Q.FullSubcategory := ⟨x,a⟩
  apply (cancel_mono (G.map (s.v.hom.app y))).mp
  rw [← u.naturality,← v.naturality]
  exact congrArg (F.map (s.v.hom.app y) ≫ ·) (t s.U (s.R.obj y))

end Splitting
end CatLib.BalancedBifunctor
