/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:47:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidedEquivalence
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.TensorCategory.LocalModule.FreeFunctor

/-! # Local induction when the algebra unit is invertible

If `𝟙 ⟶ A` is invertible, the generators identify the underlying
objects of the free local modules with the original objects. The
comparison is monoidal by the existing free–forgetful unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules

open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D] [BraidedCategory D]
    (F : C ⥤ D) (A : D) [MonObj A] [IsCommMonObj A]
    (central : ∀ X, Centralizes (F.obj X) A)

/-- The free generators are invertible when the algebra unit is. -/
theorem isIso_freeUnit [IsIso η[A]] : IsIso (freeUnit F central) := by
  let (X : C) : IsIso ((freeUnit F central).app X) := by
    change IsIso ((ρ_ (F.obj X)).inv ≫ F.obj X ◁ η[A])
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Induction along an equivalence is an equivalence if the unit on
generators is invertible. -/
theorem freeOn_isEquivalence [F.IsEquivalence] [IsIso (freeUnit F central)] :
    (freeOn F A central).IsEquivalence := by
  let G := freeOn F A central
  let : (G ⋙ forget A).IsEquivalence := Functor.isEquivalence_of_iso (asIso (freeUnit F central))
  refine { faithful := Functor.Faithful.of_comp G (forget A)
           full := Functor.Full.of_comp_faithful G (forget A)
           essSurj := ⟨fun M => ?_⟩ }
  let X := F.objPreimage M.obj.A
  let e := F.objObjPreimageIso M.obj.A
  let f := freeOnDesc F central (d := X) M e.hom
  have : IsIso f := by
    apply isIso_of_isIso_underlying
    let : IsIso (freeOnGen F central X) :=
      inferInstanceAs (IsIso ((freeUnit F central).app X))
    let : IsIso (freeOnGen F central X ≫ f.hom.f) := by
      rw [show freeOnGen F central X ≫ f.hom.f = e.hom from freeOnGen_desc F central M e.hom]
      infer_instance
    exact IsIso.of_isIso_comp_left (freeOnGen F central X) _
  exact ⟨X, ⟨asIso f⟩⟩

section Unit

open Limits
variable (D : Type*) [Category* D] [MonoidalCategory D] [BraidedCategory D]
local notation "A₀" => CommMon.X (CommMon.trivial D)
local notation "tr" => (fun X : D => Centralizes.unit_right X)
local notation "H" => freeOn (𝟭 D) (A₀) (tr)
local notation "u" => freeUnit (𝟭 D) (A := A₀) (tr)

theorem trivial_generators : IsIso (u) := by
  let : IsIso η[(A₀)] := inferInstanceAs (IsIso (𝟙 (𝟙_ D)))
  exact isIso_freeUnit (𝟭 D) (A₀) (tr)

variable [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

/-- Local induction for the tensor unit is a braided equivalence. -/
def unitEquivalence : BraidedEquivalence D (LocalModules (A₀)) := by
  letI := trivial_generators D
  letI := freeOn_isEquivalence (𝟭 D) (A₀) (tr)
  exact { equiv := (H).asEquivalence
          braided := inferInstanceAs (H).Braided }

/-- The equivalence identifies the underlying objects by the generators. -/
def unitForgetIso : 𝟭 D ≅ (unitEquivalence D).equiv.functor ⋙ forget (A₀) := by
  letI := trivial_generators D
  exact asIso (u)

theorem unitForgetIso_monoidal : NatTrans.IsMonoidal (unitForgetIso D).hom :=
  freeUnit_isMonoidal (𝟭 D) (tr)

end Unit

end CatLib.LocalModules
