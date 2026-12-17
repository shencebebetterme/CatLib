/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:58:01 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicBranch

/-! # The invertible generator of the local quotient has order four -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter Limits ModularHeight
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000

variable (N : ℕ) [NeZero N]
local notation "v" => cocycle N
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
local notation "F" => Monad.free (rightModuleMonad Rg)
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts

abbrev localFusion : BraidedFusionCategory ℂ D :=
  LocalModules.braidedFusion ℂ Rg (connected N)

attribute [local instance] localFusion

def branchTensor (i j : ℕ) : branch N i ⊗ branch N j ≅ branch N (i+j) :=
  (IsLocalModule Rg).isoMk
    (Functor.Monoidal.μIso (F) (RibbonModel.line (v) (label N i))
      (RibbonModel.line (v) (label N j)) ≪≫ (F).mapIso
      (RibbonModel.tensorLines _ _ _ ≪≫ eqToIso (by rw [label_add])))

theorem branch_unit (i : ℕ) : toSkeleton (branch N i) = 1 ↔ 4 ∣ i := by
  let := RightModules.rigid ℂ Rg (connected N).1.2
  let := RightModules.fusion ℂ Rg (connected N)
  let := FusionCategory.simpleUnit (C := RightModules Rg) ℂ
  let g := degrees N (label N i)
  let e := degreeIso N (label N i)
  have occ : Occurs g Rg ↔ 4 ∣ i := by
    unfold Occurs
    rw [← Module.finrank_pos_iff_exists_ne_zero (R := ℂ),
      (Linear.homCongr ℂ e (Iso.refl Rg)).finrank_eq, multiplicity, label_mem_L]
    split <;> omega
  rw [← occ]
  change toSkeleton (branch N i) = toSkeleton (𝟙_ D) ↔
    Occurs g (𝟙_ (RightModules Rg)).A
  rw [occurs_iff_free_iso Rg (connected N), toSkeleton_eq_toSkeleton_iff]
  constructor
  · rintro ⟨u⟩
    exact ⟨(F).mapIso e ≪≫ (IsLocalModule Rg).ι.mapIso u⟩
  · rintro ⟨u⟩
    exact ⟨(IsLocalModule Rg).isoMk ((F).mapIso e.symm ≪≫ u)⟩

theorem branch_mul (i j : ℕ) :
    toSkeleton (branch N i) * toSkeleton (branch N j) = toSkeleton (branch N (i+j)) := by
  rw [← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨branchTensor N i j⟩

/-- The degree N generates a cyclic group of local lines. -/
def generator : (Skeleton D)ˣ where
  val := toSkeleton (branch N 1)
  inv := toSkeleton (branch N 3)
  val_inv := (branch_mul N 1 3).trans ((branch_unit N 4).mpr dvd_rfl)
  inv_val := (branch_mul N 3 1).trans ((branch_unit N 4).mpr dvd_rfl)

theorem generator_pow (i : ℕ) : (generator N ^ i).val = toSkeleton (branch N i) := by
  induction i with
  | zero =>
    rw [pow_zero, Units.val_one]
    exact ((branch_unit N 0).mpr (dvd_zero _)).symm
  | succ i ih =>
    rw [pow_succ (generator N), Units.val_mul, ih]
    exact branch_mul N _ _

theorem generator_order : orderOf (generator N) = 4 := by
  have h (i : ℕ) : generator N ^ i = 1 ↔ 4 ∣ i := by
    rw [← Units.val_inj, generator_pow, Units.val_one, branch_unit]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨(h _).mpr dvd_rfl, fun m lt pos eq => (Nat.le_of_dvd pos ((h m).mp eq)).not_gt lt⟩

theorem branch_invertible (i : ℕ) : IsTensorInvertible (branch N i) :=
  (isTensorInvertible_iff_isUnit _).mpr ⟨_, generator_pow N i⟩

theorem branch_simple (i : ℕ) : Simple (branch N i) := by
  let := (localFusion N).rigid
  let := FusionCategory.simpleUnit (C := D) ℂ
  exact (branch_invertible N i).simple

def branchClass (i : Fin 4) : SimpleClass D :=
  @SimpleClass.of _ _ _ (branch N i.val) (branch_simple N _)

def branchIso (i : Fin 4) : (branchClass N i).rep ≅ branch N i.val := by
  let := branch_simple N i.val
  exact SimpleClass.repOfIso _

theorem injective_branch : Function.Injective (branchClass N) := by
  intro i j h
  let e : branch N i.val ≅ branch N j.val :=
    (branchIso N i).symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ branchIso N j
  have p := toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩
  rw [← generator_pow, ← generator_pow, Units.val_inj] at p
  exact Fin.ext (pow_injOn_Iio_orderOf
    (show i.val < orderOf (generator N) by rw [generator_order]; exact i.isLt)
    (show j.val < orderOf (generator N) by rw [generator_order]; exact j.isLt) p)

end CatLib.CyclicMetric
