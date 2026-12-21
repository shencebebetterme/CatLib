/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:01:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Ribbon

/-! # The coproduct and counit of the Drinfeld element -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

variable (R : RMatrix T)

theorem crossing (M N : T.Algebra) :
    let u := (drinfeld l r p R).sharp
    R.R.sharp.app M N ≫ R.R.sharp.app N M ≫ u.app (M ⊗ N) = u.app M ⊗ₘ u.app N := by
  let := preferred l r
  let := R.braiding
  let u := (drinfeld l r p R).sharp
  apply (cancel_mono (p.iso.hom.app (M.A ⊗ N.A))).mp
  change (R.R.sharp.app M N ≫ R.R.sharp.app N M ≫ u.app (M ⊗ N)) ≫ _ = _
  erw [assoc (R.R.sharp.app M N),assoc (R.R.sharp.app N M),drinfeld_app,p.tensor,
    ← assoc (u.app M ⊗ₘ u.app N),tensorHom_comp_tensorHom,drinfeld_app,drinfeld_app]
  rw [← assoc]
  exact congrArg T.forget.map (drinfeldIso_tensor M N)

theorem uncross (S : Exchange T) (e : S.Inverse R.R) (M N : T.Algebra) :
    let u := (drinfeld l r p R).sharp
    u.app (M ⊗ N) = S.sharp.app M N ≫ S.sharp.app N M ≫ (u.app M ⊗ₘ u.app N) := by
  dsimp only
  rw [← crossing l r p R M N,← assoc (S.sharp.app N M),
    (S.inverse_iff R.R).mp e,id_comp,← assoc,(S.inverse_iff R.R).mp e,id_comp]

theorem coproduct (S : Exchange T) (e : S.Inverse R.R) (X Y : C) :
    let u := drinfeld l r p R
    u.app (X ⊗ Y) ≫ δ T.toFunctor X Y =
      S.app X Y ≫ S.sharp.app (T.free.obj Y) (T.free.obj X) ≫
        (u.sharp.app (T.free.obj X) ⊗ₘ u.sharp.app (T.free.obj Y)) := by
  let u := drinfeld l r p R
  have h := congrArg (fun f => (T.η.app X ⊗ₘ T.η.app Y) ≫ f)
    (uncross l r p R S e (T.free.obj X) (T.free.obj Y))
  erw [← assoc (T.η.app X ⊗ₘ T.η.app Y) (S.sharp.app (T.free.obj X) (T.free.obj Y)),
    S.generators X Y] at h
  refine Eq.trans ?_ h
  change _ = _ ≫ u.app (T.obj X ⊗ T.obj Y) ≫ (T.free.obj X ⊗ T.free.obj Y).a
  erw [u.naturality_assoc (T.η.app X ⊗ₘ T.η.app Y),extend_unit T X Y]
  rfl

theorem counit : (drinfeld l r p R).app (𝟙_ C) ≫ η T.toFunctor = 𝟙 _ := by
  let := R.braiding
  let u := (drinfeld l r p R).sharp
  let I := 𝟙_ T.Algebra
  have h := crossing l r p R I I
  change (β_ I I).hom.f ≫ (β_ I I).hom.f ≫ u.app (I ⊗ I) = u.app I ⊗ₘ u.app I at h
  have t : (β_ I I).hom ≫ (β_ I I).hom = 𝟙 _ := by
    apply (cancel_mono (λ_ I).hom).mp
    rw [assoc,braiding_leftUnitor,braiding_rightUnitor,id_comp]
  have w : (β_ I I).hom.f ≫ (β_ I I).hom.f = 𝟙 _ := congrArg T.forget.map t
  rw [← assoc,w,id_comp] at h
  have n : (λ_ (𝟙_ C)).hom ≫ u.app I = u.app (I ⊗ I) ≫ (λ_ (𝟙_ C)).hom :=
    u.naturality (λ_ I).hom
  have : IsIso u := (invertible_iff _).mp (drinfeld_invertible l r p R)
  have q : u.app I ⊗ₘ u.app I = 𝟙 (𝟙_ C) ⊗ₘ u.app I := by
    apply (cancel_mono (λ_ (𝟙_ C)).hom).mp
    erw [← h,← n,id_tensorHom,leftUnitor_naturality]
    rfl
  erw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,cancel_mono] at q
  change u.app I = 𝟙 _
  apply (cancel_epi (ρ_ (𝟙_ C)).hom).mp
  erw [← rightUnitor_naturality,q,id_whiskerRight,id_comp,comp_id]
  rfl

end CatLib.Bimonad.Sovereign
