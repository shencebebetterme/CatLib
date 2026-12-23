/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:35:58 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.CentralBimodule
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Mixed
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # Splitting idempotent bimodule maps -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
namespace Mixed
open CategoryTheory Category
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- The image in left modules of a bimodule idempotent inherits the
right action, with both splitting maps right linear. -/
instance : IsIdempotentComplete (Mixed k A B) where
  idempotents_split X p hp := by
    obtain ⟨Y,i,q,h,e⟩ := IsIdempotentComplete.idempotents_split X.V p.hom
      (congrArg Hom.hom hp)
    have iq : i ≫ p.hom = i := by rw [← e,← assoc,h,id_comp]
    have pq : p.hom ≫ q = q := by rw [← e,assoc,h,comp_id]
    have inc (a) : (i ≫ (X.action a).asHom ≫ q) ≫ i = i ≫ (X.action a).asHom := by
      rw [assoc,assoc,e,p.comm,← assoc,iq]
    have proj (a) : (X.action a).asHom ≫ q = q ≫ i ≫ (X.action a).asHom ≫ q := by
      rw [← assoc,e,← p.comm_assoc,pq]
    let Z : Mixed k A B := ⟨Y,{
      toFun := fun a => End.of (i ≫ (X.action a).asHom ≫ q)
      map_zero' := by apply End.ext; simp
      map_one' := by apply End.ext; simp [h]
      map_add' := by
        intro a b
        apply End.ext
        simp [Preadditive.comp_add,Preadditive.add_comp]
      map_mul' := by
        intro a b
        apply End.ext
        rw [map_mul]
        change i ≫ ((X.action b).asHom ≫ (X.action a).asHom) ≫ q =
          (i ≫ (X.action b).asHom ≫ q) ≫ i ≫ (X.action a).asHom ≫ q
        rw [← assoc _ i,inc,assoc,assoc]
      commutes' := by
        intro c
        apply End.ext
        rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
        simp [Linear.comp_smul,Linear.smul_comp,h] }⟩
    exact ⟨Z,⟨i,inc⟩,⟨q,proj⟩,hom_ext h,hom_ext e⟩

end Mixed

namespace CentralBimodule
open CategoryTheory
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

instance : IsIdempotentComplete (CentralBimodule k A) where
  idempotents_split X p hp := by
    let Y : Mixed k A A := ⟨X.V,X.action⟩
    let q : Y ⟶ Y := ⟨p.hom,p.comm⟩
    obtain ⟨Z,i,r,h,e⟩ := IsIdempotentComplete.idempotents_split Y q
      (Mixed.hom_ext (congrArg Hom.hom hp))
    exact ⟨⟨Z.V,Z.action⟩,⟨i.hom,i.comm⟩,⟨r.hom,r.comm⟩,
      hom_ext (congrArg Mixed.Hom.hom h),hom_ext (congrArg Mixed.Hom.hom e)⟩

end CentralBimodule
end CatLib.ModuleEilenbergWatts
