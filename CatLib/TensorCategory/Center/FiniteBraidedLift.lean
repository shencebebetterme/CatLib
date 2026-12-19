/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:10:08 +08:00
-/
module

public import CatLib.FusionCategory.Center.UniqueBraidedLift
public import CatLib.TensorCategory.Center.FiniteInducedModules
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Identifying braided lifts over finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

section
variable {B C : Type*} [Category* B] [Category* C] [MonoidalCategory B] [MonoidalCategory C]
  (F : B ⥤ C) [F.Monoidal] [F.IsEquivalence]
local notation "E" => mapEquivalence F

theorem induction_forget : MonoidallyIsomorphic ((E) ⋙ Center.forget C) (Center.forget B ⋙ F) := by
  let i : (E) ⋙ Center.forget C ≅ Center.forget B ⋙ F :=
    NatIso.ofComponents (fun X => Iso.refl (F.obj X.1)) (fun f =>
      (Category.comp_id (F.map f.f)).trans (Category.id_comp _).symm)
  refine ⟨i,⟨?_,fun X Y => ?_⟩⟩
  · change (𝟙 _ ≫ 𝟙 _ ≫ ε F) ≫ 𝟙 _ = ε F ≫ F.map (𝟙 _)
    simp
  · change (𝟙 _ ≫ 𝟙 _ ≫ μ F X.1 Y.1) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ F _ _ ≫ F.map (𝟙 _)
    simp

end

variable {k : Type*} [Field k] [IsAlgClosed k]
  {B C : Type*} [Category* B] [Category* C] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
  (E : LinearBraidedEquivalence k (Center B) (Center C))
  (P : B ⥤ C) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
attribute [local instance] centerRigid

/-- A monoidal comparison after forgetting half-braidings lifts uniquely
as a transformation of braided equivalences. Central epimorphic covers
suffice, including in the nonsemisimple case. -/
theorem finite_lift_unique (Q : LinearBraidedEquivalence k (Center B) (Center C))
    (h : MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C)
      (Q.equiv.functor ⋙ Center.forget C)) : E.Isomorphic Q := by
  let F := E.equiv.functor
  let G := Q.equiv.functor
  obtain ⟨i,m⟩ := h
  have comm (X : Center B) (W : C) :
      i.hom.app X ▷ W ≫ ((G.obj X).2.β W).hom =
        ((F.obj X).2.β W).hom ≫ W ◁ i.hom.app X := by
    obtain ⟨Z,q,hq⟩ := CentralEnd.exists_central_epi k (split_of_isAlgClosed C k) W
    let Y := F.objPreimage Z
    let f : (F.obj Y).1 ⟶ W := (Center.forget C).map (F.objObjPreimageIso Z).hom ≫ q
    let : Epi f := by unfold f; infer_instance
    let : Epi ((F.obj X).1 ◁ f) := inferInstanceAs (Epi ((tensorLeft (F.obj X).1).map f))
    apply (cancel_epi ((F.obj X).1 ◁ f)).mp
    erw [whisker_exchange_assoc, HalfBraiding.naturality, ← Category.assoc,
      underlying_comm_image F G i, Category.assoc, HalfBraiding.naturality_assoc,
      whisker_exchange]
  let e : F ≅ G := NatIso.ofComponents
    (fun X => Center.isoMk ⟨i.hom.app X,comm X⟩)
    (fun f => Center.ext _ _ (i.hom.naturality f))
  have eq : Functor.whiskerRight e.hom (Center.forget C) = i.hom := by ext; rfl
  let : (Functor.whiskerRight e.hom (Center.forget C)).IsMonoidal := eq.symm ▸ m
  exact ⟨e,isMonoidal_of_whiskerRight (Center.forget C) e.hom⟩

theorem finite_induced_of_forget
    (h : MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C) (Center.forget B ⋙ P)) :
    E.Isomorphic (linearMapEquivalence P) := by
  exact finite_lift_unique E (linearMapEquivalence P) (h.trans (induction_forget P).symm)

end CatLib.FusionCenter
