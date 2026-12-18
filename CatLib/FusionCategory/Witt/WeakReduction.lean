/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:49:42 +08:00
-/
module

public import CatLib.FusionCategory.Core.Condensation
public import CatLib.FusionCategory.Core.Classification
public import CatLib.FusionCategory.Witt.Product

/-! # Anisotropic reduction of weakly group-theoretical categories -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Model k}
open FusionSeries ClosedSimpleClasses

theorem Reduces.weak (r : Reduces X Y) (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    IsWeaklyGroupTheoreticalFusion k Y.C := by
  induction r with
  | refl => exact w
  | @tail Z W _ s ih =>
    cases s with
    | condense A h _ =>
      let := LocalModules.braidedFusion k A h
      exact Z.condense_weak A h ih

theorem Reduces.integral (r : Reduces X Y) (i : IsIntegralFusion (C := X.C) k) :
    IsIntegralFusion (C := Y.C) k := by
  induction r with
  | refl => exact i
  | @tail Z W _ s ih =>
    cases s with
    | condense A h _ =>
      let := LocalModules.braidedFusion k A h
      exact Z.condense_integral A h ih

theorem trivial_tannakian (a : IsCompletelyAnisotropic k X.C)
    {T : ClosedSimpleClasses k X.C} (t : T.Tannakian) : T = ⊥ := by
  let := SimpleClass.fintype k X.C
  obtain ⟨G,g,f,j,rfl⟩ := Deequivariantization.present t
  obtain ⟨e⟩ := a (Deequivariantization.algebra j.F).X (etale (X := X) j)
  have d : fusionFPDim k (𝟙_ X.C) = fusionFPDim k (Deequivariantization.algebra j.F).X :=
    fusionFPDim_iso k ((Mon.forget _).mapIso e)
  rw [fusionFPDim_unit,regular_dim (X := X) j] at d
  by_contra ne
  have lt := strictMono_fpDim (bot_lt_iff_ne_bot.mpr ne)
  rw [bottom_eq_trivial,fpDim_trivial,image_dim,d] at lt
  exact lt.false

theorem weaklyAnisotropic_of_anisotropic (a : IsCompletelyAnisotropic k X.C) :
    WeaklyAnisotropic k X.C := fun _ _ => trivial_tannakian (X := X) a

/-- A weakly group-theoretical Witt class has a completely anisotropic
representative which remains weakly group-theoretical. -/
theorem weak_representative (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    ∃ Y : Model k, Reduces X Y ∧ IsCompletelyAnisotropic k Y.C ∧
      IsWeaklyGroupTheoreticalFusion k Y.C ∧ classOf X = classOf Y := by
  obtain ⟨Y,r,a,e⟩ := exists_anisotropic_reduction X
  exact ⟨Y,r,a,Reduces.weak r w,e⟩

end CatLib.Witt
