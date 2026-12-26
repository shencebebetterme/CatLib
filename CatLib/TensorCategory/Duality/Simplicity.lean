/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:38:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness

/-! # Simplicity and duality in a multiring category

An exact contravariant operation detecting zero objects reflects simplicity.
Apply this to the other side of a dual pair. No chosen duals of direct sums
or semisimplicity assumption are needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalPreadditive

variable {C : Type*} [Category* C] [Abelian C]

/-- A contravariant exact operation detecting zero objects reflects simplicity.
Only the two end maps of the reversed sequence enter the proof. -/
private theorem simple_of_simple_dual (D : C → C)
    (zero : ∀ X, IsZero X ↔ IsZero (D X))
    (rev : ∀ S : ShortComplex C, S.ShortExact →
      ∃ (f : D S.X₃ ⟶ D S.X₂) (g : D S.X₂ ⟶ D S.X₁) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact)
    (X : C) [Simple (D X)] : Simple X := by
  refine ⟨fun {Y} i mi => ⟨?_, ?_⟩⟩
  · intro hi h
    exact Simple.not_isZero (D X) ((zero X).mp (IsZero.of_epi_eq_zero i h))
  · intro hi
    have hs := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
      mi (inferInstanceAs (Epi (cokernel.π i)))
    have dual := rev _ hs
    dsimp only [ShortComplex.cokernelSequence] at dual
    obtain ⟨f, g, w, hfg⟩ := dual
    have : Mono f := hfg.mono_f
    have : Epi g := hfg.epi_g
    have nz : g ≠ 0 := fun h => hi (((zero Y).mpr (IsZero.of_epi_eq_zero g h)).eq_zero_of_src i)
    have : IsIso g := isIso_of_epi_of_nonzero nz
    have hf : f = 0 := (cancel_mono g).mp (by rw [w, zero_comp]; rfl)
    have z := (zero (cokernel i)).mpr (IsZero.of_mono_eq_zero f hf)
    have : Epi i := Preadditive.epi_of_cokernel_zero (z.eq_zero_of_tgt _)
    exact isIso_of_mono_of_epi i

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- In a dual pair, either object is zero exactly when the other one is zero. -/
theorem isZero_iff_of_exactPairing (X Y : C) [ExactPairing X Y] : IsZero X ↔ IsZero Y := by
  constructor
  · intro z
    have h : η_ X Y = 0 := ((tensorRight Y).map_isZero z).eq_zero_of_tgt _
    rw [IsZero.iff_id_eq_zero]
    simpa [h] using congrArg (fun f => (ρ_ Y).inv ≫ f ≫ (λ_ Y).hom)
      (ExactPairing.coevaluation_evaluation X Y).symm
  · intro z
    by_contra hx
    rw [IsZero.iff_id_eq_zero] at hx
    exact (exactPairing_maps_ne_zero X Y hx).1 (((tensorLeft X).map_isZero z).eq_zero_of_tgt _)

variable (k : Type*) [Field k] [Linear k C]
include k

section
variable [MultiringCategory k C]
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- A chosen left dual of a simple object is simple when right duals exist. -/
theorem simple_leftDual_of_simple [RightRigidCategory C] (X : C) [HasLeftDual X] [Simple X] :
    Simple (ᘁX : C) := by
  have : Simple ((ᘁX : C)ᘁ : C) :=
    Simple.of_iso (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
      (HasLeftDual.exact (Y := X)))
  refine simple_of_simple_dual (fun Y => (Yᘁ : C))
    (fun Y => isZero_iff_of_exactPairing Y (Yᘁ : C)) ?_ (ᘁX : C)
  intro S hs
  have h := rightDual_shortExact k S hs
  exact ⟨_, _, _, h⟩

/-- A chosen right dual of a simple object is simple when left duals exist. -/
theorem simple_rightDual_of_simple [LeftRigidCategory C] (X : C) [HasRightDual X] [Simple X] :
    Simple (Xᘁ : C) := by
  have : Simple (ᘁ(Xᘁ : C) : C) :=
    Simple.of_iso (leftDualIso (LeftRigidCategory.leftDual (Xᘁ : C)).exact
      (HasRightDual.exact (X := X)))
  refine simple_of_simple_dual (fun Y => (ᘁY : C))
    (fun Y => (isZero_iff_of_exactPairing (ᘁY : C) Y).symm) ?_ (Xᘁ : C)
  intro S hs
  have h := leftDual_shortExact k S hs
  exact ⟨_, _, _, h⟩

end
end CatLib
