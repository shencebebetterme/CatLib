/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:54:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Lift

/-! # Sovereign elements classify pivotal structures on the algebra category -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Sovereign
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

open Opposite
open Functor.OplaxMonoidal
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {T : Monad C} [IsBimonad T]

open MonadAlgebras Element FusionCenter CategoryTheory.Adjunction
variable [RigidCategory C] (l : LeftAntipode T) (r : RightAntipode T) (p : PivotalStructure C)

abbrev Structures := letI := preferred l r; PivotalStructure T.Algebra

def extract (v : 𝟭 T.Algebra ⟶ dd l r) : Element T :=
  flat (Functor.whiskerRight v T.forget ≫ (triangle l r p).inv)

theorem extract_app (v : 𝟭 T.Algebra ⟶ dd l r) (M : T.Algebra) :
    (extract l r p v).sharp.app M ≫ p.iso.hom.app M.A = (v.app M).f := by
  rw [extract,sharp_flat]
  change ((v.app M).f ≫ p.iso.inv.app M.A) ≫ _ = _
  erw [assoc,p.iso.inv_hom_id_app,comp_id]

theorem extracts (v : 𝟭 T.Algebra ⟶ dd l r) :
    Intertwines l r p (extract l r p v) :=
  (lifts _ _ _ _).mpr ⟨v,fun M => (extract_app l r p v M).symm⟩

def ofPivotal (v : Structures l r) : Pivot l r p := by
  letI := preferred l r
  refine ⟨extract l r p v.iso.hom,?_,extracts l r p _⟩
  rw [grouplike_iff]
  constructor
  · intro M N
    apply (cancel_mono (p.iso.hom.app (M.A ⊗ N.A))).mp
    erw [extract_app,p.tensor,← assoc,tensorHom_comp_tensorHom,extract_app,extract_app,
      v.tensor]
    rfl
  · apply (cancel_mono (p.iso.hom.app (𝟙_ C))).mp
    erw [extract_app,id_comp,pivotal_unit_component,pivotal_unit_component]
    rfl

theorem pivotal_ext {v w : Structures l r}
    (h : letI := preferred l r; ∀ M, (v.iso.hom.app M).f = (w.iso.hom.app M).f) : v = w := by
  let := preferred l r
  have : v.iso = w.iso := by
    apply Iso.ext
    exact NatTrans.ext (funext fun M => T.forget.map_injective (h M))
  cases v
  cases w
  congr

/-- Proposition 7.6. -/
def pivots : Pivot l r p ≃ Structures l r where
  toFun := toPivotal l r p
  invFun := ofPivotal l r p
  left_inv g := by
    let := preferred l r
    apply Subtype.ext
    apply sharp_inj
    ext M
    apply (cancel_mono (p.iso.hom.app M.A)).mp
    exact extract_app l r p (toPivotal l r p g).iso.hom M
  right_inv v := letI := preferred l r; pivotal_ext l r (fun M => extract_app l r p v.iso.hom M)

theorem involutory_iff :
    square l r p = 𝟙 T ↔ Intertwines l r p T.η := by
  constructor
  · intro h X
    rw [h,T.left_unit,T.right_unit]
    exact (id_comp _).symm
  · intro h
    ext X
    have e := h X
    erw [T.left_unit,T.right_unit,comp_id] at e
    exact e.symm

theorem forget_iff : letI := preferred l r; square l r p = 𝟙 T ↔
    ∃ v : Structures l r, ∀ M, (v.iso.hom.app M).f = p.iso.hom.app M.A := by
  let := preferred l r
  rw [involutory_iff]
  have t : Grouplike (T.η : Element T) := by
    rw [grouplike_iff,sharp_eta]
    exact ⟨fun _ _ => (id_tensorHom_id _ _).symm,rfl⟩
  constructor
  · intro h
    refine ⟨toPivotal l r p ⟨_,t,h⟩,fun M => ?_⟩
    change (sharp T.η).app M ≫ p.iso.hom.app M.A = _
    rw [sharp_eta,NatTrans.id_app,id_comp]
  · rintro ⟨v,h⟩
    rw [lifts,sharp_eta]
    exact ⟨v.iso.hom,fun M => (h M).trans (id_comp _).symm⟩

end CatLib.Bimonad.Sovereign
