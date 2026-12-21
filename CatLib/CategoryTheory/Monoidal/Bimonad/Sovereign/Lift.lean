/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:53:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Antiaction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Sovereign.Comonoidal

/-! # Lifting a natural transformation through the double dual -/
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

variable (a : Element T)

def Intertwines : Prop := ∀ X,
  a.app (T.obj X) ≫ T.μ.app X =
    (square l r p).app X ≫ T.map (a.app X) ≫ T.μ.app X

theorem intertwines_iff : Intertwines l r p a ↔ ∀ M : T.Algebra,
    (square l r p).app M.A ≫ T.map (a.sharp.app M) ≫ M.a = M.a ≫ a.sharp.app M := by
  constructor
  · intro h M
    have e : M.a ≫ a.app M.A = a.app (T.obj M.A) ≫ T.map M.a := a.naturality M.a
    change _ ≫ T.map (a.app M.A ≫ M.a) ≫ M.a = M.a ≫ a.app M.A ≫ M.a
    rw [← assoc M.a,e,assoc,← M.assoc,← assoc (a.app _),h,T.map_comp,assoc,← M.assoc,assoc,assoc]
  · intro h X
    have e := congrArg (fun f => T.map (T.η.app X) ≫ f) (h (T.free.obj X))
    change T.map (T.η.app X) ≫ (square l r p).app (T.obj X) ≫
      T.map (a.sharp.app (T.free.obj X)) ≫ T.μ.app X =
      T.map (T.η.app X) ≫ T.μ.app X ≫ _ at e
    erw [← assoc,(square l r p).naturality (T.η.app X),assoc,← T.map_comp_assoc,
      T.right_unit_assoc] at e
    change _ ≫ T.map ((flat a.sharp).app X) ≫ _ = _ at e
    rw [flat_sharp] at e
    exact e.symm

theorem linear_iff : Intertwines l r p a ↔ ∀ M : T.Algebra,
    T.map (a.sharp.app M ≫ p.iso.hom.app M.A) ≫ ((dd l r).obj M).a =
      M.a ≫ a.sharp.app M ≫ p.iso.hom.app M.A := by
  rw [intertwines_iff]
  apply forall_congr'
  intro M
  have e : T.map (a.sharp.app M) ≫ (square l r p).app M.A =
      (square l r p).app M.A ≫ T.map (a.sharp.app M) :=
    (square l r p).naturality (a.sharp.app M)
  rw [T.map_comp,assoc,← action,← assoc (T.map _),e,assoc]
  conv_rhs => rw [← assoc _ M.a,← assoc M.a,← assoc,cancel_mono]

def lifted (h : Intertwines l r p a) : 𝟭 T.Algebra ⟶ dd l r where
  app M := ⟨_,(linear_iff l r p a).mp h M⟩
  naturality _ _ f := by
    apply T.forget.map_injective
    exact (a.sharp ≫ (triangle l r p).hom).naturality f

theorem lifts : Intertwines l r p a ↔
    ∃ v : 𝟭 T.Algebra ⟶ dd l r,
      ∀ M, (v.app M).f = a.sharp.app M ≫ p.iso.hom.app M.A := by
  constructor
  · intro h
    exact ⟨lifted l r p a h,fun M => rfl⟩
  · rintro ⟨v,h⟩
    rw [linear_iff]
    intro M
    rw [← h]
    exact (v.app M).h

abbrev Pivot := { a : Element T // Grouplike a ∧ Intertwines l r p a }

def toPivotal (g : Pivot l r p) :
    letI := preferred l r
    PivotalStructure T.Algebra := by
  letI := preferred l r
  let v := lifted l r p g.val g.property.2
  have := (invertible_iff _).mp (invertible l r g.val g.property.1)
  have (M : T.Algebra) : IsIso (v.app M) := by
    have : IsIso (v.app M).f :=
      inferInstanceAs (IsIso (g.val.sharp.app M ≫ p.iso.hom.app M.A))
    exact T.algebra_iso_of_iso _
  have := NatIso.isIso_of_isIso_app v
  refine ⟨asIso v,fun M N => ?_⟩
  apply T.forget.map_injective
  change g.val.sharp.app (M ⊗ N) ≫ p.iso.hom.app (M.A ⊗ N.A) =
    ((g.val.sharp.app M ≫ p.iso.hom.app M.A) ⊗ₘ
      (g.val.sharp.app N ≫ p.iso.hom.app N.A)) ≫ (doubleDualTensor M.A N.A).hom
  rw [(grouplike_iff _).mp g.property.1 |>.1,p.tensor,← assoc,tensorHom_comp_tensorHom]

end CatLib.Bimonad.Sovereign
