/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:27:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernel
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Functor.Currying

/-! # A represented kernel is a coend of exterior products

The components are the matrix coefficients of the representing kernel.
The construction uses linear Yoneda on exterior products, so the coend
property holds in the nonsemisimple case as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct.HomKernel

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l
variable {k : Type l} [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  {T : DeligneTensorProduct.{v,max (v+1) l} k C D E}
  {A Z : E} {V : Dᵒᵖ ⥤ C} (h : T.HomKernel A V)

/-- A cowedge out of the diagonal exterior products defining the kernel. -/
def Dinatural (b : ∀ Y : D, T.tensor.obj.obj (V.obj (op Y), Y) ⟶ Z) : Prop :=
  ∀ {Y Y' : D} (g : Y' ⟶ Y), T.tensor.obj.map (𝟙 _ ×ₘ g) ≫ b Y =
    T.tensor.obj.map (V.map g.op ×ₘ 𝟙 Y') ≫ b Y'

private def coefficientFamily (b : ∀ Y, T.tensor.obj.obj (V.obj (op Y),Y) ⟶ Z) (hb : Dinatural b) :
    T.exteriorYoneda A ⟶ T.exteriorYoneda Z where
  app z := by
    let L := Prod.sectL C z.unop.2 ⋙ T.tensor.obj
    let : L.Additive := T.tensor.additiveLeft _
    let : L.Linear k := (T.tensor.property.1 _).2
    exact ModuleCat.ofHom ((Linear.rightComp k _ (b z.unop.2)).comp
      ((L.mapLinearMap k).comp (h.equiv z.unop.1 z.unop.2).toLinearMap))
  naturality x y g := by
    ext p
    let a := g.unop.1
    let d := g.unop.2
    change T.tensor.obj.map (h.equiv _ _ (T.tensor.obj.map (a ×ₘ d) ≫ p) ×ₘ 𝟙 _) ≫ b _ =
      T.tensor.obj.map (a ×ₘ d) ≫ T.tensor.obj.map (h.equiv _ _ p ×ₘ 𝟙 _) ≫ b _
    have comp {p q r : C × D} (f : p ⟶ q) (g : q ⟶ r) (u : T.tensor.obj.obj r ⟶ Z) :
        T.tensor.obj.map f ≫ T.tensor.obj.map g ≫ u = T.tensor.obj.map (f ≫ g) ≫ u := by
      rw [Functor.map_comp,Category.assoc]
    rw [h.natural,comp (a ×ₘ d)]
    have e : (a ×ₘ d) ≫ (h.equiv _ _ p ×ₘ 𝟙 _) = ((a ≫ h.equiv _ _ p) ×ₘ 𝟙 _) ≫ (𝟙 _ ×ₘ d) := by
      ext <;> simp [a,d]
    rw [e,Functor.map_comp,Category.assoc,hb d,comp]
    congr 2
    ext <;> simp

/-- The universal property of the coend of the matrix coefficients, for an arbitrary target. -/
theorem existsUnique_desc (b : ∀ Y, T.tensor.obj.obj (V.obj (op Y),Y) ⟶ Z) (hb : Dinatural b) :
    ∃! f : A ⟶ Z, ∀ Y, h.coefficient Y ≫ f = b Y := by
  obtain ⟨f, hf, hu⟩ := T.existsUnique_exteriorYoneda (h.coefficientFamily b hb)
  have eq (g : A ⟶ Z) : T.exteriorYonedaMap g = h.coefficientFamily b hb ↔
        ∀ Y, h.coefficient Y ≫ g = b Y := by
    constructor
    · intro hg Y
      have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (NatTrans.congr_app hg (op (V.obj (op Y), Y)))) (h.coefficient Y)
      change h.coefficient Y ≫ g = T.tensor.obj.map (h.equiv _ _ (h.coefficient _) ×ₘ 𝟙 _) ≫ b _ at he
      have id_eq : (𝟙 (V.obj (op Y)) ×ₘ 𝟙 Y) = 𝟙 (V.obj (op Y),Y) := rfl
      rw [show h.equiv _ Y (h.coefficient Y) = 𝟙 _ from LinearEquiv.apply_symm_apply _ _,id_eq,
        T.tensor.obj.map_id,Category.id_comp] at he
      exact he
    · intro hg
      ext Z p
      change p ≫ g = T.tensor.obj.map (h.equiv _ _ p ×ₘ 𝟙 _) ≫ b _
      rw [← hg,← Category.assoc,h.factor]
  exact ⟨f,(eq f).mp hf,fun g hg => hu g ((eq g).mpr hg)⟩

/-- The bifunctor whose coend is the representing kernel. -/
abbrev diagonalDiagram (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) (V : Dᵒᵖ ⥤ C) :
    Dᵒᵖ ⥤ D ⥤ E := Functor.curry.obj (V.prod (𝟭 D) ⋙ T.tensor.obj)

/-- The cowedge of canonical matrix coefficients. -/
def cowedge : Cowedge (diagonalDiagram T V) :=
  Cowedge.mk A h.coefficient (by
    intro i j g
    change T.tensor.obj.map (V.map g.op ×ₘ 𝟙 i) ≫ _ =
      T.tensor.obj.map (V.map (𝟙 (op j)) ×ₘ g) ≫ _
    rw [V.map_id]
    exact (h.coefficient_natural g).symm)

/-- In particular the kernel is a coend in the ambient Deligne category. This
colimit description may be transported by either tensor factor in a rigid category. -/
def isColimit : IsColimit h.cowedge := by
  let desc (s : Cowedge (diagonalDiagram T V)) :=
    h.existsUnique_desc s.π (by
      intro i j g
      have eq := (s.condition g).symm
      change T.tensor.obj.map (V.map (𝟙 (op i)) ×ₘ g) ≫ _ = _ at eq
      rw [V.map_id] at eq
      exact eq)
  refine Multicofork.IsColimit.mk _ (fun s => (desc s).choose) ?_ ?_
  · intro s j
    exact (desc s).choose_spec.1 j
  · intro s f hf
    exact (desc s).choose_spec.2 f hf

end CatLib.DeligneTensorProduct.HomKernel
