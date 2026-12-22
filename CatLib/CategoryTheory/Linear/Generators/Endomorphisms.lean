/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:54:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Generators.Retracts

/-! # Equivalences induced by matching endomorphisms of additive generators -/

@[expose] public section
noncomputable section
namespace CatLib.SumGenerators
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    {X : C} {Y : D}
variable {k : Type*} [Field k] [Linear k C] [Linear k D]

namespace Generator

theorem realize [HasFiniteBiproducts D] [IsIdempotentComplete D] (h : Generator X)
    (u : (X ⟶ X) →ₗ[k] (Y ⟶ Y)) (one : u (𝟙 X) = 𝟙 Y)
    (mul : ∀ f g, u (f ≫ g) = u f ≫ u g) :
    ∃ F : C ⥤ D, F.Additive ∧ F.Linear k ∧ ∃ v : F.obj X ≅ Y,
      ∀ f : X ⟶ X, F.map f ≫ v.hom = v.hom ≫ u f := by
  have split (i : Summand X) : ∃ A : D, ∃ r : Retract A Y, r.r ≫ r.i = u (i.r.r ≫ i.r.i) := by
    obtain ⟨A,j,p,e,d⟩ := IsIdempotentComplete.idempotents_split Y (u (i.r.r ≫ i.r.i))
      (by rw [← mul,assoc,i.r.retract_assoc])
    exact ⟨A,⟨j,p,e⟩,d⟩
  choose V r e using split
  have fix (i : Summand X) : (r i).i ≫ u (i.r.r ≫ i.r.i) = (r i).i := by
    rw [← e,(r i).retract_assoc]
  let A : Data k (Summand.obj (X:=X)) V := {
    map := fun i j => {
      toFun := fun f => (r i).i ≫ u (i.r.r ≫ f ≫ j.r.i) ≫ (r j).r
      map_add' := by
        intros
        simp only [Preadditive.comp_add,Preadditive.add_comp,map_add]
      map_smul' := by
        intros
        simp only [RingHom.id_apply,Linear.smul_comp,Linear.comp_smul,map_smul] }
    id := by
      intro i
      change (r i).i ≫ u (i.r.r ≫ 𝟙 _ ≫ i.r.i) ≫ (r i).r = _
      rw [id_comp,← assoc,fix,(r i).retract]
    comp := by
      intro i j l f g
      change (r i).i ≫ u (i.r.r ≫ (f ≫ g) ≫ l.r.i) ≫ (r l).r =
        ((r i).i ≫ u (i.r.r ≫ f ≫ j.r.i) ≫ (r j).r) ≫
          (r j).i ≫ u (j.r.r ≫ g ≫ l.r.i) ≫ (r l).r
      simp only [assoc,reassoc_of% (e j),← reassoc_of% mul,assoc,j.r.retract_assoc] }
  let w := whole X
  have eq : (r w).r ≫ (r w).i = 𝟙 Y := by simpa [w,whole,one] using e w
  let v : V w ≅ Y := ⟨_,_,(r w).retract,eq⟩
  refine ⟨A.extension h,inferInstance,inferInstance,A.compare h w ≪≫ v,fun f => ?_⟩
  have nat := A.natural h w w f
  simp only [Iso.trans_hom,← assoc,nat]
  rw [assoc,assoc]
  congr 1
  change ((r w).i ≫ u (𝟙 X ≫ f ≫ 𝟙 X) ≫ (r w).r) ≫ (r w).i = (r w).i ≫ u f
  simp only [assoc,id_comp,comp_id,eq]

theorem equivalence [HasFiniteBiproducts C] [IsIdempotentComplete C]
    [HasFiniteBiproducts D] [IsIdempotentComplete D]
    (h : Generator X) (h' : Generator Y) (u : (X ⟶ X) ≃ₗ[k] (Y ⟶ Y))
    (one : u (𝟙 X) = 𝟙 Y) (mul : ∀ f g, u (f ≫ g) = u f ≫ u g) :
    ∃ F : C ≌ D, F.functor.Additive ∧ F.functor.Linear k ∧ ∃ v : F.functor.obj X ≅ Y,
      ∀ f : X ⟶ X, F.functor.map f ≫ v.hom = v.hom ≫ u f := by
  obtain ⟨F,fa,fl,v,ev⟩ := h.realize u.toLinearMap one mul
  obtain ⟨G,ga,gl,w,ew⟩ := h'.realize u.symm.toLinearMap (by
    change u.symm (𝟙 Y) = _
    rw [← one,u.symm_apply_apply]) (fun f g => by
      change u.symm (f ≫ g) = u.symm f ≫ u.symm g
      apply u.injective
      rw [u.apply_symm_apply,mul,u.apply_symm_apply,u.apply_symm_apply])
  obtain ⟨a,_⟩ := h.extendIso (F:=F ⋙ G) (G:=𝟭 C) (G.mapIso v ≪≫ w) (by
    intro f
    simp only [Functor.comp_map,Functor.id_map,Iso.trans_hom,Functor.mapIso_hom,
      ← G.map_comp_assoc,ev,G.map_comp,assoc,ew,LinearEquiv.coe_coe,u.symm_apply_apply])
  obtain ⟨b,_⟩ := h'.extendIso (F:=G ⋙ F) (G:=𝟭 D) (F.mapIso w ≪≫ v) (by
    intro f
    simp only [Functor.comp_map,Functor.id_map,Iso.trans_hom,Functor.mapIso_hom,
      ← F.map_comp_assoc,ew,F.map_comp,assoc,ev,LinearEquiv.coe_coe,u.apply_symm_apply])
  exact ⟨CategoryTheory.Equivalence.mk F G a.symm b,fa,fl,v,ev⟩

end Generator
end CatLib.SumGenerators
