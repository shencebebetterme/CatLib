/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:58:03 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Basic
public import papers.P20261216_Shen_PivotalHeight.Impl.Branching
public import CatLib.FusionCategory.ModularHeight.BlockGram
public import CatLib.FusionCategory.ModularHeight.PowerBound
public import CatLib.FusionCategory.ModularHeight.UnitVacuum

/-! # The block description of a gluing in Section 10

The data specify an actual Lagrangian algebra, its ambient braided product,
and the splitting of its carrier in (10.1). The indexing follows the second
factor, with dualization absorbed in the first branch.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R] {I : Type} [Fintype I]

/-- The ambient object of the local simple indexed by `i`. -/
abbrev branch (e : I ≃ SimpleClass (LocalModules R)) (i : I) : M.C := (e i).rep.obj.A

/-- Data of the diagonal algebra from the gluing theorem (10.1). -/
structure Blocks (e : I ≃ SimpleClass (LocalModules R)) where
  X : Witt.Model ℂ
  trivial : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C)
  D : Witt.Model ℂ
  prod : Witt.Product X M D
  r : RibbonStructure D.C
  H : I → X.C
  nz : ∀ i, ¬ IsZero (H i)
  A : D.C
  [mon : MonObj A]
  lag : IsLagrangianAlgebra ℂ A
  dec : A ≅ ⨁ fun i => prod.F.obj (H i) ⊗ prod.G.obj (branch e i)

attribute [instance] Blocks.mon

namespace Blocks
variable {e : I ≃ SimpleClass (LocalModules R)} (B : Blocks e)

/-- All right modules, in the tensor convention of Theorem D. -/
def boundary : Model :=
  letI := RightModules.negativeFusion ℂ B.A B.lag.1
  letI := SimpleClass.fintype ℂ (RightModules B.A)
  Model.mk (RightModules B.A)

/-- Block twists, measured in the original ambient ribbon structure. -/
def Matches (h : IsConnectedEtaleAlgebraObject ℂ R) :
    letI := LocalModules.braidedFusion ℂ R h
    letI := (LocalModules.braidedFusion ℂ R h).rigid
    (Skeleton (LocalModules R))ˣ → Prop :=
  letI := LocalModules.braidedFusion ℂ R h
  letI := (LocalModules.braidedFusion ℂ R h).rigid
  fun w => ∀ i, B.r.θ.hom.app (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj (branch e i)) =
    (((monodromyHom (LocalModules R) w).simpleScalar ℂ (e i) : ℂ)⁻¹) •
      𝟙 (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj (branch e i))

/-- The pivot set together with its order function. -/
def Lifts (Y : M.C) : Prop :=
  ∃ E : PivotalStructure B.boundary.C ≃ {g : (Skeleton M.C)ˣ // Occurs g Y},
    ∀ u, slopeOrder u = orderOf ((E u).val ^ 2)

/-- Consequences shared by the Ising and pointed gluings. -/
theorem bounds (h : IsConnectedEtaleAlgebraObject ℂ R) :
    letI := LocalModules.braidedFusion ℂ R h
    letI := (LocalModules.braidedFusion ℂ R h).rigid
    ∀ w : (Skeleton (LocalModules R))ˣ, w ^ 2 = 1 → B.Matches h w →
      B.Lifts ((fromSkeleton (LocalModules R)).obj w.val).obj.A ∧
      (∀ n : ℕ, B.boundary.height = n → 2 ^ n ≤ Module.finrank ℂ (R ⟶ R)) ∧
      (Module.finrank ℂ (R ⟶ R) ≤ 1 → B.boundary.height = 0) ∧
      (B.boundary.height = ⊤ → 2 ≤ Module.finrank ℂ (R ⟶ R)) := by
  let := LocalModules.braidedFusion ℂ R h
  let := (LocalModules.braidedFusion ℂ R h).rigid
  let := RightModules.negativeFusion ℂ B.A B.lag.1
  intro w sq tw
  obtain ⟨E,o,powers⟩ := branching B.prod B.trivial R h B.A B.lag.1 B.r e B.H B.nz B.dec w sq tw
  have zero (one : Module.finrank ℂ (R ⟶ R) ≤ 1) : B.boundary.height = 0 := by
    obtain ⟨g,occ,gs⟩ := lift_of_unit R h one w sq
    obtain ⟨u,hu⟩ := E.surjective ⟨g,occ⟩
    have ord : slopeOrder u = 1 := by rw [o,hu]; exact orderOf_eq_one_iff.mpr gs
    refine (pivotalHeight_eq_zero_iff _).mpr ⟨u,(isSpherical_iff_slope _).mpr ?_⟩
    simpa using (slopeOrder_dvd_iff u 1).mp ord.dvd
  refine ⟨⟨E,o⟩,fun n ht => height_bound (T := B.boundary.C) R ht ?_,zero,?_⟩
  · exact fun p => ⟨(E p).val,o p,powers p⟩
  intro top
  by_contra! lt
  exact (show (⊤ : ℕ∞) ≠ 0 by simp) (top.symm.trans (zero (by omega)))

end Blocks
end CatLib.PivotalHeight
