/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:12:54 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernelCoend

/-! # Reindexing matrix coefficients by a contravariant equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct.HomKernel
open CategoryTheory Limits Opposite Category
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v l
variable {k : Type l} [Field k] {C D E B : Type*} [Category.{v} C] [Category.{v} D]
  [Category.{v} E] [Category.{v} B]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  {T : DeligneTensorProduct.{v,max (v+1) l} k C D E} {A : E}
  (e : D ≌ Bᵒᵖ) (F : B ⥤ C) (h : T.HomKernel A (e.functor.leftOp ⋙ F))

local notation "J" => T.tensor.obj

abbrev reindexed (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) : Bᵒᵖ ⥤ B ⥤ E :=
  Functor.curry.obj (e.inverse.prod F ⋙ CategoryTheory.Prod.swap D C ⋙ T.tensor.obj)

def entry (X : B) : (J).obj (F.obj X,e.inverse.obj (op X)) ⟶ A :=
  (h.equiv _ _).symm (F.map (e.counit.app (op X)).unop)

def entries : Cowedge (reindexed e F T) :=
  Cowedge.mk A (entry e F h) (by
    intro X Y f
    change (J).map (F.map (𝟙 X) ×ₘ e.inverse.map f.op) ≫ entry e F h X =
      (J).map (F.map f ×ₘ e.inverse.map (𝟙 (op Y))) ≫ entry e F h Y
    rw [F.map_id,e.inverse.map_id]
    apply (h.equiv _ _).injective
    rw [h.natural,h.natural]
    simp only [entry,LinearEquiv.apply_symm_apply,id_comp,Functor.comp_map,
      Functor.leftOp_map,Quiver.Hom.unop_op,op_id,e.functor.map_id,unop_id]
    erw [F.map_id,comp_id,← F.map_comp,← F.map_comp]
    exact congrArg F.map (congrArg Quiver.Hom.unop (e.counit.naturality f.op)))

theorem condition {s : Cowedge (reindexed e F T)} {X Y : B} (f : X ⟶ Y) :
    (J).map (F.map (𝟙 X) ×ₘ e.inverse.map f.op) ≫ s.π X =
      (J).map (F.map f ×ₘ e.inverse.map (𝟙 (op Y))) ≫ s.π Y := s.condition f

def pull (s : Cowedge (reindexed e F T)) (Y : D) :
    (J).obj ((e.functor.leftOp ⋙ F).obj (op Y),Y) ⟶ s.pt :=
  (J).map (𝟙 _ ×ₘ e.unit.app Y) ≫ s.π (e.functor.obj Y).unop

theorem pull_dinatural (s : Cowedge (reindexed e F T)) : Dinatural (pull e F s) := by
  intro Y Y' g
  have d := condition e F (s := s) (e.functor.map g).unop
  rw [Quiver.Hom.op_unop,F.map_id,e.inverse.map_id] at d
  unfold pull
  dsimp only [Functor.comp_obj,Functor.leftOp_obj,unop_op]
  rw [← assoc,← (J).map_comp]
  have w : (𝟙 (F.obj (e.functor.obj Y).unop) ×ₘ g) ≫ (𝟙 _ ×ₘ e.unit.app Y) =
      (𝟙 _ ×ₘ e.unit.app Y') ≫ (𝟙 _ ×ₘ e.inverse.map (e.functor.map g)) := by
    ext
    · simp
    · exact e.unit.naturality g
  rw [w,(J).map_comp,assoc,d,← assoc,← (J).map_comp,← assoc,← (J).map_comp]
  congr 2
  ext <;> simp

theorem recover (Y : D) :
    (J).map (𝟙 _ ×ₘ e.unit.app Y) ≫ entry e F h (e.functor.obj Y).unop = h.coefficient Y := by
  apply (h.equiv _ _).injective
  rw [h.natural]
  dsimp only [Functor.comp_obj,Functor.id_obj,op_unop]
  unfold entry coefficient
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, id_comp]
  change F.map (e.counit.app (e.functor.obj Y)).unop ≫ F.map (e.functor.map (e.unit.app Y)).unop = 𝟙 _
  erw [← F.map_comp,← unop_comp,e.functor_unit_comp,unop_id,F.map_id]

theorem descend (s : Cowedge (reindexed e F T)) (f : A ⟶ s.pt) :
    (∀ Y, h.coefficient Y ≫ f = pull e F s Y) ↔ ∀ X, entry e F h X ≫ f = s.π X := by
  constructor
  · intro hf X
    have d := condition e F (s := s) (e.counit.app (op X)).unop
    rw [Quiver.Hom.op_unop,F.map_id,e.inverse.map_id] at d
    rw [← h.factor (entry e F h X),assoc,hf,pull]
    simp only [entry,LinearEquiv.apply_symm_apply]
    dsimp only [Functor.comp_obj,Functor.id_obj,Functor.leftOp_obj,unop_op]
    have w : (F.map (e.counit.app (op X)).unop ×ₘ 𝟙 (e.inverse.obj (op X))) ≫
        (𝟙 _ ×ₘ e.unit.app _) = (𝟙 _ ×ₘ e.unit.app _) ≫ (F.map (e.counit.app (op X)).unop ×ₘ 𝟙 _) := by
      ext <;> simp
    erw [← assoc,← (J).map_comp,w,(J).map_comp,assoc,← d,← assoc,← (J).map_comp]
    have t : (𝟙 (F.obj X) ×ₘ e.unit.app (e.inverse.obj (op X))) ≫
        (𝟙 _ ×ₘ e.inverse.map (e.counit.app (op X))) = 𝟙 _ := by
      ext
      · simp
      · exact e.unit_inverse_comp _
    erw [t,(J).map_id,id_comp]
    rfl
  · intro hf Y
    rw [← recover e F h,assoc,hf]
    rfl

def entriesColimit : IsColimit (entries e F h) := by
  let w (s : Cowedge (reindexed e F T)) := h.existsUnique_desc _ (pull_dinatural e F s)
  refine Multicofork.IsColimit.mk _ (fun s => (w s).choose) ?_ ?_
  · intro s X
    exact (descend e F h s _).mp (w s).choose_spec.1 X
  · intro s f hf
    exact (w s).choose_spec.2 f ((descend e F h s f).mpr hf)

end CatLib.DeligneTensorProduct.HomKernel
