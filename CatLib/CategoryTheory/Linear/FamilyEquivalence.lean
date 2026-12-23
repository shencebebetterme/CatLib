/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:54:20 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Comparing two families and all their direct summands

A comparison need only identify the linear Hom spaces between generators,
respecting composition and identities. Passing to corners then identifies
the spaces of intertwiners between arbitrary corresponding summands.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

structure LinearFamilyEquiv (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {I : Type*}
    (X : I → C) (Y : I → D) where
  hom (i j : I) : (X i ⟶ X j) ≃ₗ[k] (Y i ⟶ Y j)
  id (i : I) : hom i i (𝟙 (X i)) = 𝟙 (Y i)
  comp {i j l : I} (f : X i ⟶ X j) (g : X j ⟶ X l) :
    hom i l (f ≫ g) = hom i j f ≫ hom j l g

namespace LinearFamilyEquiv
variable {k : Type*} [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    {I J : Type*} {X : I → C} {Y : I → D} {Z : I → E}

variable (k X) in
def map (F : C ⥤ D) [F.Additive] [F.Linear k] (ff : F.FullyFaithful) :
    LinearFamilyEquiv k X (fun i => F.obj (X i)) where
  hom _ _ := LinearEquiv.ofBijective (F.mapLinearMap k) ⟨fun _ _ => ff.map_injective,ff.map_surjective⟩
  id _ := F.map_id _
  comp := F.map_comp

variable (k) in
def iso {U : I → C} (e : ∀ i, X i ≅ U i) : LinearFamilyEquiv k X U where
  hom i j := Linear.homCongr k (e i) (e j)
  id i := by change ((e i).inv ≫ 𝟙 _) ≫ (e i).hom = _; simp
  comp {i j l} f g := by
    change ((e i).inv ≫ (f ≫ g)) ≫ (e l).hom =
      (((e i).inv ≫ f) ≫ (e j).hom) ≫ ((e j).inv ≫ g) ≫ (e l).hom
    simp

variable (e : LinearFamilyEquiv k X Y)

def symm : LinearFamilyEquiv k Y X where
  hom i j := (e.hom i j).symm
  id i := by rw [← e.id i,LinearEquiv.symm_apply_apply]
  comp {i j l} f g := by
    apply (e.hom i l).injective
    rw [e.comp,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

def trans (t : LinearFamilyEquiv k Y Z) : LinearFamilyEquiv k X Z where
  hom i j := (e.hom i j).trans (t.hom i j)
  id i := by simp [e.id,t.id]
  comp f g := by simp [e.comp,t.comp]

def reindex (a : J → I) : LinearFamilyEquiv k (X ∘ a) (Y ∘ a) where
  hom i j := e.hom (a i) (a j)
  id i := e.id (a i)
  comp := e.comp

theorem split [IsIdempotentComplete D] {i} {U : C} (r : Retract U (X i)) :
    ∃ (V : D) (s : Retract V (Y i)), e.hom i i (r.r ≫ r.i) = s.r ≫ s.i := by
  obtain ⟨V,j,q,h,d⟩ := IsIdempotentComplete.idempotents_split (Y i)
    (e.hom i i (r.r ≫ r.i)) (by rw [← e.comp,assoc,r.retract_assoc])
  exact ⟨V,⟨j,q,h⟩,d.symm⟩

variable {U : I → C} {V : I → D} (r : ∀ i, Retract (U i) (X i))
    (s : ∀ i, Retract (V i) (Y i))
    (p : ∀ i, e.hom i i ((r i).r ≫ (r i).i) = (s i).r ≫ (s i).i)

def cut (i j : I) : (U i ⟶ U j) →ₗ[k] (V i ⟶ V j) where
  toFun f := (s i).i ≫ e.hom i j ((r i).r ≫ f ≫ (r j).i) ≫ (s j).r
  map_add' _ _ := by simp [Preadditive.comp_add,Preadditive.add_comp]
  map_smul' _ _ := by simp [Linear.comp_smul,Linear.smul_comp]

include p in
theorem recover {i j} (f : U i ⟶ U j) :
    e.symm.cut s r i j (e.cut r s i j f) = f := by
  change (r i).i ≫ (e.hom i j).symm ((s i).r ≫
    ((s i).i ≫ e.hom i j ((r i).r ≫ f ≫ (r j).i) ≫ (s j).r) ≫ (s j).i) ≫ (r j).r = f
  rw [assoc,assoc,← assoc (s i).r,← p,← p,← e.comp,← e.comp,LinearEquiv.symm_apply_apply]
  simp only [assoc,Retract.retract_assoc,Retract.retract,comp_id]

def corners : LinearFamilyEquiv k U V where
  hom i j := LinearEquiv.ofBijective (e.cut r s i j) (by
    have q (i) : e.symm.hom i i ((s i).r ≫ (s i).i) = (r i).r ≫ (r i).i := by
      rw [← p]; exact (e.hom i i).symm_apply_apply _
    exact ⟨Function.LeftInverse.injective (g:=e.symm.cut s r i j) (e.recover r s p),
      fun g => ⟨_,e.symm.recover s r q g⟩⟩)
  id i := by
    change (s i).i ≫ e.hom i i ((r i).r ≫ 𝟙 _ ≫ (r i).i) ≫ (s i).r = _
    rw [id_comp,p,assoc,Retract.retract_assoc,Retract.retract]
  comp {i j l} f g := by
    change e.cut r s i l (f ≫ g) = e.cut r s i j f ≫ e.cut r s j l g
    simp only [cut,LinearMap.coe_mk,AddHom.coe_mk,assoc]
    rw [← assoc (s j).r,← p,← assoc (e.hom i j _),← e.comp,← assoc (e.hom i j _),← e.comp]
    simp only [assoc,Retract.retract_assoc]

include e in
theorem scalar_iff (i : I) :
    Function.Bijective (algebraMap k (End (X i))) ↔
      Function.Bijective (algebraMap k (End (Y i))) := by
  let u : End (X i) ≃ₗ[k] End (Y i) :=
    End.linearEquiv.trans ((e.hom i i).trans End.linearEquiv.symm)
  have t : ⇑(algebraMap k (End (Y i))) = u ∘ algebraMap k (End (X i)) := by
    funext a
    apply End.ext
    change a • 𝟙 _ = e.hom i i (a • 𝟙 _)
    rw [map_smul,e.id]
  rw [t]
  exact (u.bijective.of_comp_iff' _).symm

def congr {i j} (f : X i ≅ X j) : Y i ≅ Y j where
  hom := e.hom i j f.hom
  inv := e.hom j i f.inv
  hom_inv_id := by rw [← e.comp,f.hom_inv_id,e.id]
  inv_hom_id := by rw [← e.comp,f.inv_hom_id,e.id]

end LinearFamilyEquiv
end CatLib
