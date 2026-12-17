/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:22:13 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Reconstruction
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.FusionCategory.Center.Morita

/-! # Braided recovery of loops and Morita invariance inside a component

Right translation identifies a braided input with endomorphisms of
its regular module. We use the existing monoidal structure on these
endomorphisms, and transport the braiding along the monoidal inverse
of right translation. Separately, linked simple objects have linearly
braided equivalent Drinfeld centers, by categorical Morita theory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe w v u t

section
open MonoidalCategory Functor.LaxMonoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [BraidedCategory C] (e : C ≌ D) [e.functor.Monoidal]

/-- Pull the braiding back along the monoidal inverse, keeping the
tensor product already present on the target. -/
@[instance_reducible] def braidingAlong : BraidedCategory D := by
  letI := e.inverseMonoidal
  exact BraidedCategory.ofFullyFaithful e.inverse

/-- The original functor preserves this braiding with its *original*
tensorator. Cancel the inverse tensorator after using monoidality of
the unit of the equivalence. -/
@[instance_reducible] def braidedAlong :
    letI := braidingAlong e
    e.functor.Braided := by
  letI := e.inverseMonoidal
  letI b := braidingAlong e
  letI : e.inverse.Braided := {
    braided X Y := by
      simp +instances [b, braidingAlong, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  letI : e.unitIso.hom.IsMonoidal := inferInstanceAs e.unit.IsMonoidal
  letI : (e.functor ⋙ e.inverse).LaxBraided := Functor.LaxBraided.ofNatIso e.unitIso
  refine { (inferInstance : e.functor.Monoidal) with braided := ?_ }
  intro X Y
  apply e.inverse.map_injective
  apply (cancel_epi (μ e.inverse (e.functor.obj X) (e.functor.obj Y))).mp
  simp only [Functor.map_comp, Functor.LaxBraided.braided_assoc]
  have h := Functor.LaxBraided.braided (F := e.functor ⋙ e.inverse) X Y
  change (_ ≫ e.inverse.map (μ e.functor X Y)) ≫ _ = _ ≫ _ ≫ e.inverse.map (μ e.functor Y X) at h
  simpa only [Category.assoc, Functor.comp_obj, Functor.comp_map] using h

end

namespace ModCat
open MonoidalCategory
variable (k : Type t) [Field k] (C : Type u) [Category.{v} C]
    [MultifusionCategory k C] [BraidedCategory C]

/-- Braiding of endomorphisms at the regular object induced by the input. -/
@[instance_reducible] def regularBraided : BraidedCategory (EndMonoidal (regular k C)) :=
  braidingAlong (regularEnd k C)

/-- The equivalence sends `X` to `m ↦ m ⊗ X` as a braided tensor functor. -/
def braidedRecovery :
    letI := regularBraided k C
    LinearBraidedEquivalence k C (EndMonoidal (regular k C)) := by
  letI := regularBraided k C
  exact { equiv := regularEnd k C, braided := braidedAlong (regularEnd k C) }

end ModCat

section
variable {B : Type u} [Bicategory.{w,v} B] {X Y : B} (k : Type t) [Field k]
    [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] [HasAdjoints B] [SimpleObject X] [SimpleObject Y]

/-- The Drinfeld center of the loop category does not depend, up to
linear braided equivalence, on the simple basepoint of a component. -/
theorem Linked.equivalentCenters (h : Linked X Y) :
    HaveEquivalentCenters k (EndMonoidal X) (EndMonoidal Y) := by
  let := endFusion k X
  let := endFusion k Y
  exact (h.morita k).equivalentCenters

end
end CatLib.TwoCategory
