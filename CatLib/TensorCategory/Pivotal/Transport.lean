/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:01:02 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Pivotal.Trace

/-! # Transporting a double-dual lift along a strong monoidal functor

A lift is specified by two exact pairings. Their two cap equations characterize
naturality, without identifying chosen duals. The functor transports these
equations and the tensor product of lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PivotalTransport
open CategoryTheory MonoidalCategory FusionCenter
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

variable {C E : Type*} [Category* C] [Category* E]
  [MonoidalCategory C] [MonoidalCategory E] {X Y : C}

/-- A map and its opposite mate satisfy both cap equations. -/
structure Compatible (P : Pairings X) (Q : Pairings Y) (f : X ⟶ Y)
    (g : Q.dual ⟶ P.dual) : Prop where
  forward : g ▷ X ≫ P.forward.evaluation' = Q.dual ◁ f ≫ Q.forward.evaluation'
  backward : f ▷ Q.dual ≫ Q.backward.evaluation' = X ◁ g ≫ P.backward.evaluation'

private theorem mate_cap (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) (g : Q.dual ⟶ P.dual)
    (h : g ▷ X ≫ P.forward.evaluation' = Q.dual ◁ f ≫ Q.forward.evaluation') :
    @rightAdjointMate C _ _ X Y P.right Q.right f = g := by
  let E := @tensorRightHomEquiv C _ _ Q.dual X P.dual (𝟙_ C) P.forward
  apply (cancel_mono (λ_ P.dual).inv).mp
  exact (@tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y P.right Q.right f).symm.trans
    ((congrArg E h.symm).trans
      (@tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X Q.dual P.right g))

/-- The two cap equations characterize morphisms of lifts to the double dual. -/
theorem compatible_iff [RightRigidCategory C] (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) :
    (∃ g, Compatible P Q f g) ↔
      f ≫ Q.liftIso.hom = P.liftIso.hom ≫ (doubleDual C).map f := by
  constructor
  · rintro ⟨g, h⟩
    exact P.liftIso_natural Q f g (mate_cap P Q f g h.forward)
      (mate_cap Q.swap P.swap g f h.backward)
  intro h
  let g := @rightAdjointMate C _ _ X Y P.right Q.right f
  refine ⟨g, @rightAdjointMate_comp_evaluation C _ _ X Y P.right Q.right f, ?_⟩
  have h₁ := rightMate_with_pairings (RightRigidCategory.rightDual X) P.right
    (RightRigidCategory.rightDual Y) Q.right f
  change fᘁ ≫ P.firstIso.hom = Q.firstIso.hom ≫ g at h₁
  have h₂ := rightMate_with_pairings Q.left (RightRigidCategory.rightDual Q.dual)
    P.left (RightRigidCategory.rightDual P.dual) g
  let t := @rightAdjointMate C _ _ Q.dual P.dual Q.left P.left g
  change t ≫ Q.secondIso.hom = P.secondIso.hom ≫ gᘁ at h₂
  have hh := congrArg rightAdjointMate h₁
  simp only [comp_rightAdjointMate] at hh
  have ht : t = f := by
    apply (cancel_mono Q.liftIso.hom).mp
    rw [h]
    change t ≫ Q.secondIso.hom ≫ Q.firstIso.homᘁ =
      (P.secondIso.hom ≫ P.firstIso.homᘁ) ≫ (fᘁ)ᘁ
    rw [← Category.assoc, h₂, Category.assoc, ← hh, ← Category.assoc]
  have he := @rightAdjointMate_comp_evaluation C _ _ Q.dual P.dual Q.left P.left g
  change t ▷ Q.dual ≫ Q.backward.evaluation' = X ◁ g ≫ P.backward.evaluation' at he
  rwa [ht] at he

theorem tensor_cap (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).forward.evaluation' =
      (α_ Q.dual P.dual (X ⊗ Y)).hom ≫ Q.dual ◁ (α_ P.dual X Y).inv ≫
      Q.dual ◁ (P.forward.evaluation' ▷ Y) ≫ Q.dual ◁ (λ_ Y).hom ≫ Q.forward.evaluation' := by
  change 𝟙 ((Q.dual ⊗ P.dual) ⊗ X ⊗ Y) ⊗≫ Q.dual ◁ (P.forward.evaluation' ▷ Y) ⊗≫
    Q.forward.evaluation' = _
  monoidal

/-- Send the two pairings of `X` to a pair of pairings of `F.obj X`. -/
def push (F : C ⥤ E) [F.Monoidal] (P : Pairings X) : Pairings (F.obj X) where
  dual := F.obj P.dual
  forward := letI := P.forward; mapExactPairing F _ _
  backward := letI := P.backward; mapExactPairing F _ _

variable (F : C ⥤ E) [F.Monoidal]

private theorem push_fwd (P : Pairings X) :
    (push F P).forward.evaluation' =
      μ F P.dual X ≫ F.map P.forward.evaluation' ≫ Functor.OplaxMonoidal.η F := rfl

private theorem push_bwd (P : Pairings X) :
    (push F P).backward.evaluation' =
      μ F X P.dual ≫ F.map P.backward.evaluation' ≫ Functor.OplaxMonoidal.η F := rfl

theorem push_natural [RightRigidCategory E] (P : Pairings X) (Q : Pairings Y)
    (f : X ⟶ Y) (g : Q.dual ⟶ P.dual) (h : Compatible P Q f g) :
    F.map f ≫ (push F Q).liftIso.hom =
      (push F P).liftIso.hom ≫ (doubleDual E).map (F.map f) := by
  apply (compatible_iff _ _ _).mp
  refine ⟨F.map g, ?_, ?_⟩
  · rw [push_fwd, push_fwd]
    change _ ≫ _ = F.obj Q.dual ◁ F.map f ≫ _
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
      h.forward]
  · rw [push_bwd, push_bwd]
    change F.map f ▷ F.obj Q.dual ≫ _ = _
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc,
      h.backward]

private def close (P : Pairings X) (Y : C) : P.dual ⊗ X ⊗ Y ⟶ Y :=
  (α_ P.dual X Y).inv ≫ P.forward.evaluation' ▷ Y ≫ (λ_ Y).hom

private theorem close_map (P : Pairings X) (Y : C) :
    F.obj P.dual ◁ μ F X Y ≫ μ F P.dual (X ⊗ Y) ≫ F.map (close P Y) =
      close (push F P) (F.obj Y) := by
  unfold close
  rw [push_fwd]
  simp only [F.map_comp, associativity_inv_assoc, comp_whiskerRight, Category.assoc,
    left_unitality F, whiskerRight_η_ε_assoc, μ_natural_left_assoc]
  rfl

private theorem cap (P : Pairings X) (Q : Pairings Y) :
    (P.tensor Q).forward.evaluation' =
      (α_ Q.dual P.dual (X ⊗ Y)).hom ≫ Q.dual ◁ close P Y ≫ Q.forward.evaluation' := by
  simp only [close, tensor_cap, whiskerLeft_comp, Category.assoc]

private theorem push_tensor_cap (P : Pairings X) (Q : Pairings Y) :
    μ F Q.dual P.dual ▷ (F.obj X ⊗ F.obj Y) ≫ F.obj (Q.dual ⊗ P.dual) ◁ μ F X Y ≫
      (push F (P.tensor Q)).forward.evaluation' =
      ((push F P).tensor (push F Q)).forward.evaluation' := by
  rw [cap, ← close_map]
  change _ ≫ _ ≫ μ F (Q.dual ⊗ P.dual) (X ⊗ Y) ≫
      F.map (P.tensor Q).forward.evaluation' ≫ Functor.OplaxMonoidal.η F =
    (α_ (F.obj Q.dual) (F.obj P.dual) (F.obj X ⊗ F.obj Y)).hom ≫
    F.obj Q.dual ◁ _ ≫ μ F Q.dual Y ≫ F.map Q.forward.evaluation' ≫ _
  rw [cap, F.map_comp, F.map_comp, Category.assoc (F.map _), ← whisker_exchange_assoc, associativity_assoc,
    associator_naturality_right_assoc]
  simp only [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]

theorem push_tensor [RightRigidCategory E] (P : Pairings X) (Q : Pairings Y) :
    μ F X Y ≫ (push F (P.tensor Q)).liftIso.hom =
      ((push F P).liftIso.hom ⊗ₘ (push F Q).liftIso.hom) ≫
      (doubleDualTensor (F.obj X) (F.obj Y)).hom ≫ (doubleDual E).map (μ F X Y) := by
  have h : Compatible ((push F P).tensor (push F Q)) (push F (P.tensor Q))
      (μ F X Y) (Functor.OplaxMonoidal.δ F Q.dual P.dual) := by
    constructor
    · rw [← push_tensor_cap, whiskerRight_δ_μ_assoc]
      rfl
    · have e := push_tensor_cap F Q.swap P.swap
      change μ F X Y ▷ _ ≫ (F.obj (X ⊗ Y)) ◁ μ F Q.dual P.dual ≫ _ = _ at e
      rw [← whisker_exchange_assoc] at e
      change μ F X Y ▷ _ ≫ _ =
        (F.obj X ⊗ F.obj Y) ◁ Functor.OplaxMonoidal.δ F Q.dual P.dual ≫
        ((push F Q.swap).tensor (push F P.swap)).forward.evaluation'
      rw [← e, whiskerLeft_δ_μ_assoc]
  have h' := (compatible_iff _ _ _).mp ⟨_, h⟩
  rw [Pairings.liftIso_tensor, Iso.trans_hom, Category.assoc] at h'
  exact h'

end CatLib.Frobenius.PivotalTransport
