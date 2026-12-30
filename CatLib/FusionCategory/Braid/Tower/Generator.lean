/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:55:16 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Generators.Endomorphisms
public import CatLib.FusionCategory.FusionChannels.GeneratorRecognition

/-! # Extending a tensor comparison on an additive generator -/

@[expose] public section
noncomputable section
namespace CatLib.TensorLink
open CategoryTheory MonoidalCategory Category Limits SumGenerators
open ChannelComparison.Labels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [IsAlgClosed k]
    {C D : Type*} [Category.{0} C] [FusionCategory k C]
    [Category.{0} D] [FusionCategory k D] {F : C ⥤ D} [F.Additive] {X : C} {Y : D}

attribute [local instance] Abelian.hasFiniteBiproducts

omit [IsAlgClosed k] in
theorem Covers.generator (h : Covers X) : Generator X := by
  intro U
  obtain ⟨n,V,s,⟨e⟩⟩ := IsMultifusionCategory.semisimple (k:=k) U
  have pieces (i : Fin n) : Nonempty (Retract (V i) X) := by
    let := s i
    obtain ⟨v⟩ := h (SimpleClass.of (V i))
    obtain ⟨w⟩ := SimpleClass.of_eq_iff.mp (SimpleClass.of_rep (SimpleClass.of (V i)))
    exact ⟨⟨w.inv ≫ v.i,v.r ≫ w.hom,by rw [assoc,v.retract_assoc,w.inv_hom_id]⟩⟩
  refine ⟨⟨n,fun i => ⟨V i,(pieces i).some⟩,fun i => e.hom ≫ biproduct.π V i,
    fun i => biproduct.ι V i ≫ e.inv,?_,?_,?_⟩⟩
  · simp only [assoc,← Preadditive.comp_sum]
    simp only [← assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp,biproduct.total,id_comp,e.hom_inv_id]
  · intro i
    simp only [assoc,e.inv_hom_id_assoc,biproduct.ι_π_self]
  intro i j ne
  simp [ne]

omit [IsAlgClosed k] in
theorem Covers.tensorator (h : Covers X)
    (u : F.obj X ⊗ F.obj X ≅ F.obj (X ⊗ X))
    (left : ∀ a : X ⟶ X, F.map a ▷ F.obj X ≫ u.hom = u.hom ≫ F.map (a ▷ X))
    (right : ∀ a : X ⟶ X, F.obj X ◁ F.map a ≫ u.hom = u.hom ≫ F.map (X ◁ a)) :
    ∃ v : curriedTensorPre F ≅ curriedTensorPost F,
      (v.hom.app X).app X = u.hom := by
  let A := curriedTensorPre F
  let B := curriedTensorPost F
  let : (A.obj X).Additive := inferInstanceAs (F ⋙ tensorLeft (F.obj X)).Additive
  let : (B.obj X).Additive := inferInstanceAs (tensorLeft X ⋙ F).Additive
  have gen := h.generator (k:=k)
  obtain ⟨v,hv⟩ := gen.extendIso (F:=A.obj X) (G:=B.obj X) u right
  have natural (a : X ⟶ X) : A.map a ≫ v.hom = v.hom ≫ B.map a := by
    ext U
    apply gen.ext (A.obj X)
    intro p
    rw [NatTrans.naturality,NatTrans.naturality,NatTrans.comp_app,NatTrans.comp_app,hv]
    exact congrArg (· ≫ (B.obj X).map p) (left a)
  obtain ⟨w,hw⟩ := gen.extendIso (F:=A) (G:=B) v natural
  exact ⟨w,by rw [hw,hv]⟩

variable (u : curriedTensorPre F ≅ curriedTensorPost F)
local notation "m" => fun A B => Iso.app (Iso.app u A) B

omit [IsAlgClosed k] in
theorem Covers.triple (h : Covers X)
    (eq : (m X X).hom ▷ F.obj X ≫ (m (X ⊗ X) X).hom ≫ F.map (α_ X X X).hom =
      (α_ _ _ _).hom ≫ F.obj X ◁ (m X X).hom ≫ (m X (X ⊗ X)).hom) (A : C) :
    (m A X).hom ▷ F.obj X ≫ (m (A ⊗ X) X).hom ≫ F.map (α_ A X X).hom =
      (α_ _ _ _).hom ≫ F.obj A ◁ (m X X).hom ≫ (m A (X ⊗ X)).hom := by
  apply h.test (F ⋙ tensorRight (F.obj X) ⋙ tensorRight (F.obj X))
  intro f
  have l := TensorComparison.left_natural F u f (𝟙 X) (𝟙 X)
  have r := TensorComparison.right_natural F u f (𝟙 X) (𝟙 X)
  have a := associator_naturality f (𝟙 X) (𝟙 X)
  simp only [F.map_id,tensorHom_id,id_whiskerRight] at l r a
  change (F.map f ▷ F.obj X) ▷ F.obj X ≫ _ = (F.map f ▷ F.obj X) ▷ F.obj X ≫ _
  rw [reassoc_of% l,← F.map_comp,a,F.map_comp,associator_naturality_left_assoc,r]
  simpa only [assoc] using eq =≫ F.map (f ▷ (X ⊗ X))

end CatLib.TensorLink
