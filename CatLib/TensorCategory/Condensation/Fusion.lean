/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:38:40 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.FiniteModules
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.CategoryTheory.Monoidal.Duality.Retract

/-! # Fusion structure after condensation

Free modules have duals by strong monoidality. Separability makes every module
a retract of a free one, and the abelian module category splits the dual
idempotents. Connectedness identifies the scalars of the tensor unit.
See Davydov–Müger–Nikshych–Ostrik, §3.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A]

/-- Over a separable commutative algebra each module and its dual are summands
of free modules. The resulting left and right pairings use the tensor `⊗_A`. -/
@[instance_reducible] def rigid [IsCommMonObj A] (sep : IsSeparableAlgebraObject A) : RigidCategory (RightModules A) where
  rightDual M := by
    let F := (rightModuleMonad A).free
    let : HasRightDual (F.obj M.A) :=
      { rightDual := F.obj (M.Aᘁ), exact := mapExactPairing F M.A (M.Aᘁ) }
    exact RetractDuality.rightDual (nonempty_freeRetract sep M).some
  leftDual M := by
    let F := (rightModuleMonad A).free
    let : HasLeftDual (F.obj M.A) :=
      { leftDual := F.obj (ᘁM.A), exact := mapExactPairing F (ᘁM.A) M.A }
    exact RetractDuality.leftDual (nonempty_freeRetract sep M).some

/-- For a connected étale algebra `A` in a braided fusion category, the category
`C_A` of right modules with tensor `⊗_A` and unit `A` is a fusion category. -/
@[instance_reducible] def fusion (h : IsConnectedEtaleAlgebraObject k A) : FusionCategory k (RightModules A) := by
  let := h.1.1
  let := rigid k A h.1.2
  let := finiteAbelian_of_separable k A h.1.2
  let I := 𝟙_ (RightModules A)
  have dim : Module.finrank k (End I) = 1 :=
    End.linearEquiv.finrank_eq.trans ((unitEndLinearEquiv k A).finrank_eq.trans h.2)
  let : FiniteDimensional k (End I) := FiniteDimensional.of_finrank_pos (by omega)
  let : Nontrivial (End I) := (Module.finrank_pos_iff (R := k)).mp (by omega)
  let : IsFusionCategory k (RightModules A) := {
    semisimple := semisimple_of_fusion k h.1.2
    unit_scalars := ⟨(algebraMap k (End I)).injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap k (End I))
        (by rw [Module.finrank_self, dim])).mp (algebraMap k (End I)).injective⟩ }
  exact FusionCategory.ofExisting k _

end CatLib.RightModules
