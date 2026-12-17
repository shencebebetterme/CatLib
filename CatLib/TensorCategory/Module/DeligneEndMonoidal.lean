/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:16:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.DeligneEndFamily

/-! # Monoidal descent with values in right exact endofunctors

We use the same coherence diagrams as in `DeligneMonoidalDescent`,
with pointwise extension and detection for the non-rigid target.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct.EndFamily

open CategoryTheory Limits MonoidalCategory Functor
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    (T : DeligneTensorProduct.{v,u} k C D P)
local notation "A" => RightExactLinearFunctor k M M
local notation "J" => T.tensor.obj

open MonoidalCategory.Functor Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal

variable [MonoidalCategory (C × D)] [MonoidalCategory P] [RigidCategory P]
    [MonoidalPreadditive P] [MonoidalLinear k P]
    [T.tensor.obj.Monoidal] (F : P ⥤ RightExactLinearFunctor k M M) (hF : Rex F)
    (G : C × D ⥤ RightExactLinearFunctor k M M) [G.Monoidal] (e : T.tensor.obj ⋙ F ≅ G)

/-- The isomorphism defining the descended tensorator. -/
def tensoratorOfExterior (i : T.tensor.obj ⋙ F ≅ G) : curriedTensorPre F ≅ curriedTensorPost F := by
  let pre : restriction T (curriedTensorPre F) ≅ curriedTensorPre G := by
    exact curriedTensorPreFunctor.mapIso i
  let post : restriction T (curriedTensorPost F) ≅ curriedTensorPost G := by
    exact (postcompose₂.obj F).mapIso (curriedTensorPreIsoPost T.tensor.obj) ≪≫ curriedTensorPostFunctor.mapIso i
  exact extendIso T (S := curriedTensorPre F) (U := curriedTensorPost F)
    ⟨fun x => hF.left (F.obj x), fun y => hF.right (F.obj y)⟩
    ⟨fun x => hF.pre (tensorLeft x), fun y => hF.pre (tensorRight y)⟩
    (pre ≪≫ curriedTensorPreIsoPost G ≪≫ post.symm)

@[reassoc]
theorem tensoratorOfExterior_app (x y : C × D) :
    ((tensoratorOfExterior T F hF G e).hom.app (T.tensor.obj.obj x)).app (T.tensor.obj.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ T.tensor.obj x y) := by
  simp [tensoratorOfExterior, extendIso]

section Coherence
omit [RigidCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
open Functor.LaxMonoidal.ofBifunctor
variable {N : Type*} [Category* N] [MonoidalCategory N]
    (K : P ⥤ N) (H : C × D ⥤ N) [H.Monoidal] (i : T.tensor.obj ⋙ K ≅ H)
    (a : curriedTensorPre K ≅ curriedTensorPost K)
    (pure : ∀ x y, (a.hom.app (T.tensor.obj.obj x)).app (T.tensor.obj.obj y) =
      (i.hom.app x ⊗ₘ i.hom.app y) ≫ μ H x y ≫ i.inv.app (x ⊗ y) ≫ K.map (δ T.tensor.obj x y))

set_option backward.defeqAttrib.useBackward true in
include pure in
/-- The tensorator on any two objects presented by isomorphisms to exterior products. -/
theorem tensoratorOfExterior_app_iso {x y : C × D} {p q : P}
    (pIso : p ≅ T.tensor.obj.obj x) (j : q ≅ T.tensor.obj.obj y) :
    (a.hom.app p).app q =
      ((K.map pIso.hom ≫ i.hom.app x) ⊗ₘ (K.map j.hom ≫ i.hom.app y)) ≫
      μ H x y ≫ i.inv.app (x ⊗ y) ≫ K.map (δ T.tensor.obj x y ≫ (pIso.inv ⊗ₘ j.inv)) := by
  have h₁ := (a.hom.app p).naturality j.hom
  have h₂ := congr_app (a.hom.naturality pIso.hom) (T.tensor.obj.obj y)
  dsimp at h₁ h₂ ⊢
  rw [← cancel_mono (K.map (p ◁ j.hom)), ← h₁, ← cancel_mono (K.map (pIso.hom ▷ T.tensor.obj.obj y)),
    Category.assoc, ← h₂, pure, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp, ← tensorHom_def', ← Functor.map_comp, Category.assoc,
    tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
include pure in
theorem assoc_pure (x y z : C × D) :
    (((firstMap a.hom).app (T.tensor.obj.obj x)).app (T.tensor.obj.obj y)).app (T.tensor.obj.obj z) =
      (((secondMap a.hom).app (T.tensor.obj.obj x)).app (T.tensor.obj.obj y)).app (T.tensor.obj.obj z) := by
  dsimp
  rw [pure, pure,
    tensoratorOfExterior_app_iso T K H i a pure (μIso T.tensor.obj _ _) (Iso.refl _),
    tensoratorOfExterior_app_iso T K H i a pure (Iso.refl _) (μIso T.tensor.obj _ _)]
  monoidal_simps
  simp only [comp_obj, μIso_hom, Iso.refl_hom, Category.id_comp, μIso_inv, Iso.refl_inv,
    MonoidalCategory.whiskerLeft_id, Category.comp_id, Functor.map_comp, Category.assoc,
    ← comp_whiskerRight_assoc, δ_μ_map_assoc, Iso.inv_hom_id_app, id_whiskerRight,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_tensor]
  simp [← whisker_exchange_assoc, tensor_whiskerLeft_symm, -tensor_whiskerLeft,
    ← Functor.LaxMonoidal.associativity_assoc H, ← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
include pure in
theorem left_pure (x : C × D) :
    (leftMapₗ K).app (T.tensor.obj.obj x) =
    ((topMapₗ (εIso H ≪≫ i.symm.app _ ≪≫ K.mapIso (εIso T.tensor.obj).symm).hom ≫
      a.hom.app (𝟙_ P) ≫ bottomMapₗ K).app (T.tensor.obj.obj x)) := by
  have h := NatTrans.congr_app (a.hom.naturality (εIso T.tensor.obj).inv) (T.tensor.obj.obj x)
  dsimp at h ⊢
  monoidal_simps
  simp [reassoc_of% h, pure, ← comp_whiskerRight_assoc,
    -comp_whiskerRight, tensorHom_def, ← whisker_exchange_assoc, ← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
include pure in
theorem right_pure (x : C × D) :
    (leftMapᵣ K).app (T.tensor.obj.obj x) =
    ((topMapᵣ (εIso H ≪≫ i.symm.app _ ≪≫ K.mapIso (εIso T.tensor.obj).symm).hom ≫
      ((flipFunctor _ _ _).map a.hom).app (𝟙_ P) ≫ bottomMapᵣ K).app (T.tensor.obj.obj x)) := by
  have h := (a.hom.app (T.tensor.obj.obj x)).naturality (εIso T.tensor.obj).inv
  dsimp at h ⊢
  monoidal_simps
  simp [reassoc_of% h, pure, tensorHom_def,
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Functor.map_comp]

end Coherence

set_option backward.defeqAttrib.useBackward true in
/-- A strong monoidal comparison on pure pairs descends to the whole category. -/
def coreMonoidalOfExterior : F.CoreMonoidal := by
  refine Functor.CoreMonoidal.ofBifunctor
    (εIso G ≪≫ e.symm.app _ ≪≫ F.mapIso (εIso T.tensor.obj).symm) (tensoratorOfExterior T F hF G e) ?_ ?_ ?_
  · apply hom₃_ext T
    · exact fun x => ⟨fun y => hF.left (F.obj x ⊗ F.obj y),
        fun z => (hF.left (F.obj x)).right (F.obj z)⟩
    · exact fun x => ⟨fun y => hF.pre (tensorLeft y ⋙ tensorLeft x),
        fun z => hF.pre (tensorRight z ⋙ tensorLeft x)⟩
    · exact fun y z => (hF.right (F.obj y)).right (F.obj z)
    · exact fun y z => hF.pre (tensorRight (y ⊗ z))

    · exact assoc_pure T F G e _ (tensoratorOfExterior_app T F hF G e)
  · exact hom_ext T (hF.left (𝟙_ A)) hF (left_pure T F G e _ (tensoratorOfExterior_app T F hF G e))
  · exact hom_ext T (hF.right (𝟙_ A)) hF (right_pure T F G e _ (tensoratorOfExterior_app T F hF G e))

@[instance_reducible]
def monoidalOfExterior : F.Monoidal := (coreMonoidalOfExterior T F hF G e).toMonoidal

@[reassoc] theorem monoidalOfExterior_ε :
    letI := monoidalOfExterior T F hF G e
    ε F = ε G ≫ e.inv.app _ ≫ F.map (η T.tensor.obj) := rfl

@[reassoc] theorem monoidalOfExterior_μ (x y : C × D) :
    letI := monoidalOfExterior T F hF G e
    μ F (T.tensor.obj.obj x) (T.tensor.obj.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ T.tensor.obj x y) :=
  tensoratorOfExterior_app T F hF G e x y

/-- The original comparison on exterior products is monoidal. -/
theorem monoidalOfExterior_isMonoidal :
    letI := monoidalOfExterior T F hF G e
    e.hom.IsMonoidal := by
  let := monoidalOfExterior T F hF G e
  refine ⟨?_, fun x y => ?_⟩
  · simp [monoidalOfExterior_ε]
  · simp [monoidalOfExterior_μ]

end CatLib.DeligneTensorProduct.EndFamily
