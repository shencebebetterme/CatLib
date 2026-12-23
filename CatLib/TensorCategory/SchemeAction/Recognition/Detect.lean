/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:56:49 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Free

/-! # Diagonal balance forces cocommutativity -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace Recognition
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {V W : FiniteModuleRep k H}
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra
variable {C D : Type*} [Category.{u} C] [Category.{u} D] [MonoidalCategory C]
  [TensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)
open scoped Bimonad

namespace Tests
variable {G : D ⥤ D} [G.OplaxMonoidal] (d : Tests k H D) (e : (leftActionMonad D (cofree k H)).toFunctor ≅ G)
  (u : e.hom.app (𝟙_ D) ≫ η G = d.counit)
  (p : ∀ X Y, e.hom.app (X ⊗ Y) ≫ δ G X Y = d.pair X Y ≫ (e.hom.app X ⊗ₘ e.hom.app Y))

include u p in
theorem operators (x : G.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) (h : H)
    (w : point (k := k) h ⊵ₗ 𝟙_ D ≫ d.counit = e.hom.app (𝟙_ D) ≫ x) :
    e.hom.app X ≫ left G x X = point (k := k) h ⊵ₗ X ≫ e.hom.app X ∧
    e.hom.app X ≫ right G x X = point (k := k) h ⊵ₗ X ≫ e.hom.app X := by
  let t (Y : D) := point (k := k) h ⊵ₗ Y
  have tn {Y Z : D} (f : Y ⟶ Z) : (M).toFunctor.map f ≫ t Z = t Y ≫ (M).toFunctor.map f :=
    action_exchange _ _
  have a : e.hom.app (𝟙_ D ⊗ X) ≫ δ G (𝟙_ D) X ≫ x ▷ G.obj X =
      t _ ≫ e.hom.app _ ≫ δ G (𝟙_ D) X ≫ η G ▷ G.obj X := by
    rw [← assoc,p,← tensorHom_id,assoc,tensorHom_comp_tensorHom,comp_id,← w,
      ← assoc (e.hom.app _),p,← tensorHom_id (η G),assoc (d.pair _ _),
      tensorHom_comp_tensorHom,comp_id,u,← assoc (t _)]
    change _ = (point (k := k) h ⊵ₗ _ ≫ d.pair _ _) ≫ _
    rw [d.first,assoc,← tensorHom_id,tensorHom_comp_tensorHom,id_comp]
  have b : e.hom.app (X ⊗ 𝟙_ D) ≫ δ G X (𝟙_ D) ≫ G.obj X ◁ x =
      t _ ≫ e.hom.app _ ≫ δ G X (𝟙_ D) ≫ G.obj X ◁ η G := by
    rw [← assoc,p,← id_tensorHom,assoc,tensorHom_comp_tensorHom,comp_id,← w,
      ← assoc (e.hom.app _),p,← id_tensorHom _ (η G),assoc (d.pair _ _),
      tensorHom_comp_tensorHom,comp_id,u,← assoc (t _)]
    change _ = (point (k := k) h ⊵ₗ _ ≫ d.pair _ _) ≫ _
    rw [d.second,assoc,← id_tensorHom,tensorHom_comp_tensorHom,id_comp]
  have l : e.hom.app X ≫ left G x X = t X ≫ e.hom.app X := by
    rw [left,Bimonad.Induced.l,assoc,← e.hom.naturality_assoc,reassoc_of% a,
      left_unitality_hom,reassoc_of% tn,e.hom.naturality_assoc,← G.map_comp,
      Iso.inv_hom_id,G.map_id,comp_id]
  have r : e.hom.app X ≫ right G x X = t X ≫ e.hom.app X := by
    rw [right,Bimonad.Induced.r,assoc,← e.hom.naturality_assoc,reassoc_of% b,
      right_unitality_hom,reassoc_of% tn,e.hom.naturality_assoc,← G.map_comp,
      Iso.inv_hom_id,G.map_id,comp_id]
  exact ⟨l,r⟩

include u p in
theorem left_right (x : G.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) : left G x X = right G x X := by
  obtain ⟨h,w⟩ := d.all (e.hom.app _ ≫ x)
  obtain ⟨l,r⟩ := d.operators e u p x X h w
  exact (cancel_epi (e.hom.app X)).mp (l.trans r.symm)

end Tests

end Recognition
end CatLib.SchemeAction