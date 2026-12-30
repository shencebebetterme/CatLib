/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:16:01 +08:00
-/
module

public import CatLib.FusionCategory.CondensableAdjunction
public import CatLib.FusionCategory.CondensationChains
public import CatLib.FusionCategory.EtaleLifting
public import CatLib.FusionCategory.DominantExtensions

/-! # Lifting algebra extensions through a dominant tensor functor

For the right adjoint `R` of a dominant braided tensor functor, every
connected étale extension of `R(B)` is induced by one of `B`. This is
a lifting statement for individual algebra maps. It implies surjectivity
on principal upper sets and reflection of maximality on algebra classes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorFunctor CondensableAlgebraClass
open scoped CategoryTheory.Obj ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Additive] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F)

namespace IsDominant

include dom a

/-- Lift a given algebra extension, with its actual morphism and an
algebra isomorphism commuting with the extension maps. -/
theorem lift_algebraMap {B : D} [MonObj B] {Y : C} [MonObj Y]
    (hb : IsConnectedEtaleAlgebraObject k B) (hy : IsConnectedEtaleAlgebraObject k Y)
    (g : R.mapMon.obj (Mon.mk B) ⟶ Mon.mk Y) :
    ∃ (Z : D) (_ : MonObj Z) (_ : IsConnectedEtaleAlgebraObject k Z)
      (f : Mon.mk B ⟶ Mon.mk Z) (i : R.mapMon.obj (Mon.mk Z) ≅ Mon.mk Y),
      R.mapMon.map f ≫ i.hom = g := by
  let := hb.1.1
  let := hy.1.1
  let := (induced_condensable (k := k) a).1.1
  let b : (connectedEtale k D).FullSubcategory := ⟨CommMon.mk B, hb⟩
  let y : (connectedEtale k C).FullSubcategory := ⟨CommMon.mk Y, hy⟩
  obtain ⟨z, f, i, e⟩ := lift_under_extension (dom.connectedEtale_under (k := k) a) b y g
  exact ⟨z.obj.X, z.obj.mon, z.property, f.hom.hom, i, e⟩

/-- The dimension scaling factor also applies to algebra classes. -/
theorem fpDim_rightAdjoint (x : CondensableAlgebraClass k D) :
    fpDim (rightAdjoint a x) = (fusionGlobalFPDim (C := C) k /
      fusionGlobalFPDim (C := D) k) * fpDim x := by
  refine Quotient.inductionOn x ?_
  intro B
  exact dom.fusionFPDim_rightAdjoint k a B.obj.X

/-- The dimension scale of a dominant right adjoint cancels in relative indices. -/
theorem fpIndex_rightAdjoint (x y : CondensableAlgebraClass k D) :
    fpIndex (rightAdjoint a x) (rightAdjoint a y) = fpIndex x y :=
  fpIndex_of_scale (rightAdjoint a) (dom.fpDim_rightAdjoint a) x y

/-- The pullback preserves strict inclusions of connected étale algebras. -/
theorem strictMono_rightAdjoint :
    StrictMono (rightAdjoint (k := k) a) :=
  strictMono_of_fpIndex (rightAdjoint a) (dom.fpIndex_rightAdjoint a)

/-- The pullback maps each principal upper set onto the corresponding
principal upper set. -/
theorem rightAdjoint_image_Ici (x : CondensableAlgebraClass k D) :
    rightAdjoint a '' Set.Ici x = Set.Ici (rightAdjoint a x) := by
  let := (induced_condensable (k := k) a).1.1
  exact extensionClasses_image_Ici (dom.connectedEtale_under (k := k) a) x

/-- Every strict extension chain in the source beginning at the specified
pullback lifts to the target, preserving all the indices and the length. -/
theorem lift_rightAdjoint_series (x : CondensableAlgebraClass k D)
    (p : LTSeries (CondensableAlgebraClass k C)) (start : p.head = rightAdjoint a x) :
    ∃ q : LTSeries (CondensableAlgebraClass k D), q.head = x ∧
      q.map (rightAdjoint a) (dom.strictMono_rightAdjoint a) = p :=
  (dom.strictMono_rightAdjoint a).lift_series_of_image_Ici
    (dom.rightAdjoint_image_Ici a) x p start

/-- Pullback preserves the maximal length of all further strict condensations. -/
theorem coheight_rightAdjoint (x : CondensableAlgebraClass k D) :
    Order.coheight (rightAdjoint a x) = Order.coheight x :=
  (dom.strictMono_rightAdjoint a).coheight_of_image_Ici (dom.rightAdjoint_image_Ici a) x

/-- All remaining condensation lengths above the induced algebra are measured
by the Krull dimension of the algebra order of the target. -/
theorem coheight_induced :
    (Order.coheight (of (induced_condensable (k := k) a)) : WithBot ℕ∞) =
      Order.krullDim (CondensableAlgebraClass k D) := by
  rw [← Order.coheight_bot_eq_krullDim, ← dom.coheight_rightAdjoint a]
  rfl

/-- The range consists exactly of extensions of the induced unit. -/
theorem rightAdjoint_range :
    Set.range (rightAdjoint (k := k) a) = Set.Ici (of (induced_condensable (k := k) a)) := by
  have h := dom.rightAdjoint_image_Ici a (⊥ : CondensableAlgebraClass k D)
  rw [Set.Ici_bot, Set.image_univ] at h
  exact h

/-- Maximality of connected étale algebras can be tested before or
after pullback by the right adjoint. -/
theorem isMax_rightAdjoint_iff (x : CondensableAlgebraClass k D) :
    IsMax (rightAdjoint a x) ↔ IsMax x := by
  rw [← Order.coheight_eq_zero, dom.coheight_rightAdjoint a, Order.coheight_eq_zero]

/-- The induced unit is maximal precisely when the target is
completely anisotropic. -/
theorem isMax_induced_iff :
    IsMax (of (induced_condensable (k := k) a)) ↔ IsCompletelyAnisotropic k D :=
  (dom.isMax_rightAdjoint_iff a (⊥ : CondensableAlgebraClass k D)).trans
    isMax_bot_iff_anisotropic

/-- An ordered list of strict indices leads from a given class to a
maximal class exactly when it does so after dominant pullback. -/
theorem terminalSeries_rightAdjoint_iff (x : CondensableAlgebraClass k D) (indices : List ℝ) :
    Nonempty (terminalSeries (rightAdjoint a x) indices) ↔
      Nonempty (terminalSeries x indices) :=
  terminalSeries_nonempty_iff (rightAdjoint a) (dom.strictMono_rightAdjoint a)
    (dom.fpIndex_rightAdjoint a) (dom.rightAdjoint_image_Ici a) x indices

end IsDominant
end CatLib
