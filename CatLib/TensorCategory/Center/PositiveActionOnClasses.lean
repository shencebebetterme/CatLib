/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:30:19 +08:00
-/
module

public import CatLib.TensorCategory.Center.PositiveBoundary
public import CatLib.FusionCategory.Center.RestrictionAction

/-! # The action on Picard classes and the Peiffer identity -/

@[expose] public section
noncomputable section
namespace CatLib.PicardClasses
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open MonoidallyIsomorphic FusionCenter DualModuleCategory BraidedAutEquivClass
open Functor.LaxMonoidal
set_option maxHeartbeats 1700000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [FiniteTensorCategory k C] [BraidedCategory C]
local notation "P" => Center.ofBraided C
local notation "N" => reverseBraided (A := C)
local notation "Aut" => BraidedAutEquivClass k C
local notation "St" => trivialOn k (P)
local notation "ind" => braidedInductionHom k C
local notation "A" => PicardClasses k C
local notation "f" => positiveIso k C
local notation "b" => positiveBoundary k C

/-- The action on classes obtained by conjugation on the center. -/
def positiveAction : Aut →* MulAut (A) :=
  (MulAut.congr (f).symm).toMonoidHom.comp (restrictionAction k C)

theorem positiveAction_apply (g : Aut) (m : A) :
    (f) (positiveAction k C g m) = restrictionAction k C g ((f) m) :=
  (f).apply_symm_apply _

theorem positive_equivariant (g : Aut) (m : A) :
    (b) (positiveAction k C g m) = g * (b) m * g⁻¹ := by
  change restrictionHom k C ((f) _) = _
  rw [positiveAction_apply]
  exact restriction_equivariant k C g _

/-- Only commutation with the opposite stabilizer is needed for the
second crossed module identity. -/
theorem peiffer_of_commute
    (h : ∀ x ∈ trivialOn k (N), ∀ y ∈ trivialOn k (P), Commute x y)
    (m n : A) : positiveAction k C ((b) m) n = m * n * m⁻¹ := by
  apply (f).injective
  rw [positiveAction_apply,map_mul,map_mul,map_inv]
  apply Subtype.ext
  rw [restrictionAction_val]
  let g := (ind) ((b) m)
  let x := ((f) m).val
  let y := ((f) n).val
  have p : x⁻¹ * g ∈ trivialOn k (N) := by
    apply (restricts_one_iff _ _).mp
    have q := (restricts_negative ((f) m)).inv.mul (induced_negative k C ((b) m))
    change Restricts (N) (x⁻¹ * g) (((b) m)⁻¹ * (b) m) at q
    rw [inv_mul_cancel] at q
    exact q
  have r : x⁻¹ * g * y = y * (x⁻¹ * g) := h _ p _ ((f) n).property
  change g * y * g⁻¹ = x * y * x⁻¹
  calc
    _ = x * (x⁻¹ * g * y) * g⁻¹ := by group
    _ = _ := by rw [r]; group

/-- The factorizable case on the module classes themselves. -/
def factorizableModule {B : Type*} [Category* B] [Abelian B] [Linear k B]
    {T : DeligneTensorProduct.{v,max u v} k C C B} (h : IsFactorizable k C T) :
    CrossedModule (A) (Aut) where
  boundary := b
  action := positiveAction k C
  equivariant := positive_equivariant k C
  peiffer m n := by
    apply (positiveBoundaryIso k C h).injective
    rw [positiveBoundaryIso_apply,positiveBoundaryIso_apply,positive_equivariant,
      map_mul,map_mul,map_inv]

end CatLib.PicardClasses
