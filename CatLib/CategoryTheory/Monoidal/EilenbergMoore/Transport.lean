/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:01:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.KleisliUniversal

/-! # Transporting a monoidal monad along a monad isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

section
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F G : C ⥤ D} [G.LaxMonoidal] (e : F ≅ G)

def transported (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) :=
  (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y ≫ e.inv.app _

@[reassoc] theorem transported_eq (X Y : C) :
    transported e X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y := by
  rw [transported,assoc,assoc,Iso.inv_hom_id_app,comp_id]

@[instance_reducible] def pullLax : F.LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom (ε G ≫ e.inv.app _) (transported e)
    (fun {X Y U V} f g => by
      apply (cancel_mono (e.hom.app (Y ⊗ V))).mp
      rw [assoc,assoc,e.hom.naturality,transported_eq,transported_eq_assoc,
        tensorHom_comp_tensorHom_assoc,e.hom.naturality,e.hom.naturality,← tensorHom_comp_tensorHom,
        assoc,μ_natural])
    (fun X Y Z => by
      apply (cancel_mono (e.hom.app (X ⊗ Y ⊗ Z))).mp
      simp only [assoc,e.hom.naturality,transported_eq_assoc,transported_eq,
        tensorHom_comp_tensorHom_assoc,id_comp]
      rw [← tensorHom_comp_whiskerRight_assoc,← tensorHom_comp_whiskerLeft_assoc,
        Functor.LaxMonoidal.associativity,associator_naturality_assoc])
    (fun X => by
      apply (cancel_mono (e.hom.app X)).mp
      rw [assoc,assoc,e.hom.naturality,transported_eq_assoc,tensorHom_comp_tensorHom_assoc,
        assoc,Iso.inv_hom_id_app,comp_id,id_comp,tensorHom_def',assoc,
        ← left_unitality,leftUnitor_naturality])
    (fun X => by
      apply (cancel_mono (e.hom.app X)).mp
      rw [assoc,assoc,e.hom.naturality,transported_eq_assoc,tensorHom_comp_tensorHom_assoc,
        assoc,Iso.inv_hom_id_app,comp_id,id_comp,MonoidalCategory.tensorHom_def,
        assoc,← right_unitality,rightUnitor_naturality])

theorem pull_monoidal : letI := pullLax e; e.hom.IsMonoidal := by
  let := pullLax e
  exact ⟨by
    change (ε G ≫ e.inv.app _) ≫ e.hom.app _ = _
    rw [assoc,Iso.inv_hom_id_app,comp_id],transported_eq e⟩

end


variable {S T : Monad C} [IsMonoidalMonad T] (e : S ≅ T)
local notation "i" => MonadIso.toNatIso e

@[instance_reducible] def pullMonad : IsMonoidalMonad S := by
  let := pullLax (i)
  let := pull_monoidal (i)
  let := MonoidalKleisli.unit_monoidal T
  let := MonoidalKleisli.mul_monoidal T
  have hu : S.η = T.η ≫ (i).inv := by
    apply NatTrans.ext
    funext X
    rw [NatTrans.comp_app]
    exact ((i).app X).eq_comp_inv.mpr (e.hom.app_η X)
  have hm : S.μ = ((i).hom ◫ (i).hom) ≫ T.μ ≫ (i).inv := by
    apply NatTrans.ext
    funext X
    rw [NatTrans.comp_app,NatTrans.comp_app,← assoc]
    apply ((i).app X).eq_comp_inv.mpr
    rw [NatTrans.hcomp_app,← (i).hom.naturality]
    exact e.hom.app_μ X
  let : S.η.IsMonoidal := by rw [hu]; infer_instance
  let : S.μ.IsMonoidal := by rw [hm]; infer_instance
  exact MonoidalKleisli.ofCells S

theorem pullMonad_monoidal : letI := pullMonad e; (i).hom.IsMonoidal :=
  pull_monoidal (i)

end CatLib.MonoidalEM
