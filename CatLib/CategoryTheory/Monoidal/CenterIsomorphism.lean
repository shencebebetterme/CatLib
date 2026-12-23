/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:24:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Monoidal.CenterOpposite
public import Mathlib.CategoryTheory.IsoCat

/-! # Tensor isomorphisms induce braided isomorphisms on centers -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory RelativeHalfBraiding RelativeCenter
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

instance CenterOpposite.iso : (CenterOpposite.functor C).IsIso where
  bijective_obj := ⟨fun _ _ h => congrArg CenterOpposite.unobj h,
    fun X => ⟨CenterOpposite.unobj X,rfl⟩⟩

namespace FusionCenter
variable (F : C ⥤ D) [F.Monoidal] [F.IsIso]

theorem mapped_crossing (X : C) (b : HalfBraiding X) (Y : C) :
    (((mapEquivalence F).obj ⟨X,b⟩).2.β (F.obj Y)).hom =
      (mapCrossing F (b.β Y)).hom :=
  extendedCrossing_image F (ofTensorFunctor F ⟨X,b⟩) Y

theorem center_injective : Function.Injective (mapEquivalence F).obj := by
  rintro ⟨X,b⟩ ⟨Y,c⟩ h
  have d : F.obj X = F.obj Y := congrArg Sigma.fst h
  obtain rfl := F.bijective_obj.1 d
  have e : ((mapEquivalence F).obj ⟨X,b⟩).2 = ((mapEquivalence F).obj ⟨X,c⟩).2 :=
    (Sigma.mk.inj h).2.eq
  have t : b.β = c.β := by
    funext U
    apply Iso.ext
    apply F.map_injective
    have w := congrArg (fun z : HalfBraiding (F.obj X) => (z.β (F.obj U)).hom) e
    rw [mapped_crossing,mapped_crossing,mapCrossing_hom,mapCrossing_hom] at w
    exact (cancel_mono _).mp ((cancel_epi _).mp w)
  cases b
  cases c
  congr

theorem center_surjective : Function.Surjective (mapEquivalence F).obj := by
  rintro ⟨Y,c⟩
  obtain ⟨X,rfl⟩ := F.bijective_obj.2 Y
  let b := ((restrict F).obj ⟨_,c⟩).2
  let p := preimageHalfBraiding F (X := X) b
  refine ⟨⟨X,p⟩,?_⟩
  let q : HalfBraiding (F.obj X) := ((mapEquivalence F).obj ⟨X,p⟩).2
  suffices q = c from congrArg (fun r => (⟨_,r⟩ : Center D)) this
  have w : q.β = c.β := by
    funext V
    obtain ⟨U,rfl⟩ := F.bijective_obj.2 V
    apply Iso.ext
    unfold q
    rw [mapped_crossing]
    change (mapCrossing F (preimageCrossing F b U)).hom = (b.β U).hom
    simp [mapCrossing_hom,preimageCrossing]
  generalize q = q' at *
  cases q'
  cases c
  congr

instance map_isIso : (mapEquivalence F).IsIso where
  bijective_obj := ⟨center_injective F,center_surjective F⟩

end FusionCenter
end CatLib
