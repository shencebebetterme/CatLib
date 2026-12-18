/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:20:21 +08:00
-/
module

public import CatLib.FusionCategory.Grading.IntegralCore
public import CatLib.FusionCategory.Dimension.IntegralSubcategory

/-! # Weak anisotropy and characteristic fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} {C : Type (u+1)} [Field k] [IsAlgClosed k] [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
local notation "P" => invertibles k C
local notation "R" => (invertibles k C).centralizer
local notation "E" => invertibles k C ⊓ (invertibles k C).centralizer


set_option maxHeartbeats 850000

def WeaklyAnisotropic (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [CategoryTheory.Category C]
    [BraidedFusionCategory k C] : Prop :=
  ∀ S : ClosedSimpleClasses k C, S.Characteristic → S.Tannakian → S = ⊥

omit [Fintype (SimpleClass C)] in
theorem Characteristic.mem {S : ClosedSimpleClasses k C} (h : S.Characteristic)
    (e : LinearBraidedEquivalence k C C) (X : C) :
    S.property (e.equiv.functor.obj X) ↔ S.property X := by
  rw [← comapEquivalence_property k e.equiv,h e]

variable (S : ClosedSimpleClasses k C) (h : S.Characteristic)

def restrictAuto (e : LinearBraidedEquivalence k C C) :
    LinearBraidedEquivalence k S.Category S.Category := by
  let p : LinearBraidedEmbedding k S.Category C :=
    { F := S.property.ι ⋙ e.equiv.functor
      ff := S.property.fullyFaithfulι.comp e.equiv.fullyFaithfulFunctor }
  let L := p.restrict S.property (fun X => (h.mem e X.obj).mpr X.property)
  let := L.ff.full
  let := L.ff.faithful
  let : L.F.EssSurj := ⟨fun X => by
    apply (p.restrict_essImage _ _ _).mpr
    exact ⟨⟨e.equiv.inverse.obj X.obj,(h.mem e.symm _).mpr X.property⟩,
      ⟨e.equiv.counitIso.app X.obj⟩⟩⟩
  let : L.F.IsEquivalence := {}
  exact { equiv := L.F.asEquivalence, braided := L.braided,
          additive := L.additive, linear := L.linear }

attribute [local instance] subBraided

include h in
theorem inside_characteristic [Fintype (SimpleClass S.Category)]
    {T : ClosedSimpleClasses k S.Category} (t : T.Characteristic) :
    (S.inside T).Characteristic := by
  intro e
  let U := S.inside T
  apply le_antisymm <;> apply (property_le_iff ..).mp
  · intro X hx
    have m : U.property (e.equiv.functor.obj X) := (comapEquivalence_property k e.equiv U X).mp hx
    let Y : S.Category := ⟨X,(h.mem e X).mp ((property_le_iff ..).mpr (S.inside_self T) _ m)⟩
    let l := restrictAuto S h e
    exact (S.inside_iff T Y).mpr ((t.mem l Y).mp
      ((S.inside_iff T (l.equiv.functor.obj Y)).mp m))
  · intro X hx
    let Y : S.Category := ⟨X,(property_le_iff ..).mpr (S.inside_self T) _ hx⟩
    let l := restrictAuto S h e
    exact (comapEquivalence_property k e.equiv U X).mpr
      ((S.inside_iff T (l.equiv.functor.obj Y)).mpr ((t.mem l Y).mpr ((S.inside_iff T Y).mp hx)))

variable [CharZero k]

include h in
theorem WeaklyAnisotropic.restrict (w : WeaklyAnisotropic k C) :
    WeaklyAnisotropic k S.Category := by
  let := SimpleClass.fintype k S.Category
  intro T ch tan
  have eq := w _ (inside_characteristic S h ch) (S.inside_tannakian T tan)
  by_contra ne
  have lt := strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)
  have d := S.inside_fpDim T
  rw [eq,bottom_eq_trivial,fpDim_trivial] at d
  rw [bottom_eq_trivial,fpDim_trivial,d] at lt
  exact lt.false

theorem WeaklyAnisotropic.pointed (w : WeaklyAnisotropic k C)
    (weak : IsWeaklyGroupTheoreticalFusion k C) (int : IsIntegralFusion (C := C) k) :
    IsPointedTensorCategory (C := C) := by
  by_contra np
  obtain ⟨T,ch,t,ne⟩ := characteristic_tannakian int weak np
  exact ne (w T ch t)

omit [CharZero k] in
theorem characteristic_integral : (integralClasses k C).Characteristic := by
  intro e
  apply SetLike.ext
  intro i
  change (comapEquivalence k e.equiv (integralClasses k C)).mem i ↔ (integralClasses k C).mem i
  rw [← simple_rep,← simple_rep,comapEquivalence_property,integralClasses_iff,integralClasses_iff,
    fusionFPDim_map k e.equiv.functor (fun V W => (Functor.Monoidal.μIso _ V W).symm)
      (Functor.Monoidal.εIso _).symm]

theorem WeaklyAnisotropic.integral_pointed (w : WeaklyAnisotropic k C)
    (weak : IsWeaklyGroupTheoreticalFusion k C) :
    IsPointedTensorCategory (C := (integralClasses k C).Category) := by
  let := SimpleClass.fintype k (integralClasses k C).Category
  apply (w.restrict _ characteristic_integral).pointed (weak.subcategory _)
  intro X
  rw [fpDim_obj]
  exact (integralClasses_iff k X.obj).mp X.property

end CatLib.ClosedSimpleClasses
