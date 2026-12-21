/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:21:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Retract
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Regular

/-! # A retraction of bimonads augments the cross quotient -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
variable [MonoidalCategory C] {T P : Monad C} [IsBimonad T] [IsBimonad P]
    {f : T ⟶ P} (t : IsBimonadHom f)
local notation "R" => Monad.algebraFunctorOfMonadHom f
variable {g : P ⟶ T} (s : IsBimonadHom g) (h : f ≫ g = 𝟙 T)
local notation "W" => Monad.algebraFunctorOfMonadHom g
variable {L : T.Algebra ⥤ P.Algebra} (a : L ⊣ Monad.algebraFunctorOfMonadHom f)

def sectionIso (h : f ≫ g = 𝟙 T) : 𝟭 T.Algebra ≅ (W) ⋙ (R) :=
  NatIso.ofComponents (fun M => Monad.Algebra.isoMk
    (A := M) (B := (R).obj ((W).obj M)) (Iso.refl M.A) (by
      change T.map (𝟙 _) ≫ f.app M.A ≫ g.app M.A ≫ M.a = M.a ≫ 𝟙 _
      rw [T.map_id,id_comp,← assoc,retract_app h,id_comp,comp_id])) (by
    intro M N k
    exact Monad.Algebra.Hom.ext ((comp_id k.f).trans (id_comp k.f).symm))

theorem section_monoidal :
    letI := restrictMonoidal t
    letI := restrictMonoidal s
    (sectionIso h).hom.IsMonoidal := by
  let := restrictMonoidal t
  let := restrictMonoidal s
  constructor
  · apply Monad.Algebra.Hom.ext
    change 𝟙 (𝟙_ C) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rfl
  · intro M N
    apply Monad.Algebra.Hom.ext
    change 𝟙 (M.A ⊗ N.A) ≫ 𝟙 _ = (𝟙 M.A ⊗ₘ 𝟙 N.A) ≫ 𝟙 _ ≫ 𝟙 _
    rw [id_tensorHom_id,id_comp,id_comp]

def augmentation (t : IsBimonadHom f) (s : IsBimonadHom g) (h : f ≫ g = 𝟙 T) :
    letI := quotientBimonad a t
    Augmentation a.toMonad := by
  let := restrictMonoidal t
  let := restrictMonoidal s
  let := a.leftAdjointOplaxMonoidal
  have := section_monoidal t s h
  let c := CategoryTheory.Adjunction.id (C := T.Algebra)
  let v := monadMap c a (W) (sectionIso h)
  have b : IsBimonadHom v := bimonadMap c a (W) (sectionIso h)
  exact {
    e := v.toNatTrans
    unit X := v.app_η X
    mul X := by
      have z := v.app_μ X
      change _ = (_ ≫ _) ≫ 𝟙 _ at z
      erw [comp_id] at z
      exact z
    tensor X Y := by
      have z := b.tensor X Y
      change v.app (X ⊗ Y) ≫ 𝟙 _ ≫ 𝟙 _ = _ at z
      rw [comp_id,comp_id] at z
      exact z.symm
    one := by
      have z := b.unit
      change v.app _ ≫ 𝟙 _ ≫ 𝟙 _ = _ at z
      rw [comp_id,comp_id] at z
      exact z }

theorem augmentation_action (M : T.Algebra) :
    letI := quotientBimonad a t
    ((augmentation a t s h).e.app M).f =
      (L.map ((sectionIso h).hom.app M) ≫ a.counit.app ((W).obj M)).f := by
  let c := CategoryTheory.Adjunction.id (C := T.Algebra)
  have e := transform_action c a (W) (sectionIso h) M
  change transform c a (W) (sectionIso h) M ≫ 𝟙 M ≫ (sectionIso h).hom.app M = _ at e
  erw [id_comp] at e
  have z := congrArg Monad.Algebra.Hom.f e
  change (transform c a (W) (sectionIso h) M).f ≫ 𝟙 M.A = _ at z
  erw [comp_id] at z
  exact z

end CatLib.Bimonad.Cross
