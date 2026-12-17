/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:43:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarResolution
public import CatLib.FusionCategory.Frobenius.TraceExact
public import Mathlib.Algebra.Homology.Additive

/-! # The invariant Hochschild complex in every degree

The cyclic differential is the alternating sum of adjacent multiplications
and the rotated last face. Inserting the unit intertwines this differential
with the trace of the two-sided bar differential.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {k : Type*} [Field k] [Abelian C] [MonoidalPreadditive C] [Linear k C]
    (p : Rotation k C)
local notation "D" => Bimod (Mon.mk B) (Mon.mk B)
local notation "T" => Rotation.traceFunctor B p

/-- Trace of one free right extension. -/
def traceStep (M : D) : (T).obj (step B M) ≃ₗ[k] (𝟙_ C ⟶ M.X) :=
  Rotation.traceEquiv B p M.actLeft M.one_actLeft M.left_assoc

omit [MonoidalPreadditive C] in
theorem trace_step_map {M N : D} (f : M ⟶ N) (x : 𝟙_ C ⟶ M.X) :
    traceStep B p N ((T).map ((stepFunctor B).map f) ((traceStep B p M).symm x)) =
      x ≫ f.hom := by
  change Rotation.cyclic B p N.actLeft ((x ≫ insert B _) ≫ f.hom ▷ B) = _
  rw [Category.assoc, insert_natural, ← Category.assoc]
  exact Rotation.cyclic_insert B p N.one_actLeft _

omit [MonoidalPreadditive C] in
/-- Tracing the last multiplication moves the last factor to the front. -/
theorem trace_last (M : D) (x : 𝟙_ C ⟶ M.X ⊗ B) :
    traceStep B p M ((T).map (last B (step B M)) ((traceStep B p (step B M)).symm x)) =
      Rotation.cyclic B p M.actLeft x := by
  change Rotation.cyclic B p M.actLeft
    ((x ≫ insert B (step B M).X) ≫ (last B (step B M)).hom) = _
  rw [Category.assoc, insert_last]
  change Rotation.cyclic B p M.actLeft (x ≫ 𝟙 (M.X ⊗ B)) = _
  rw [Category.comp_id]

variable (P : Bimod (Mon.mk B) (Mon.mk B))

/-- Invariant chains with coefficients in P. -/
abbrev chains (n : ℕ) := 𝟙_ C ⟶ (word B P n).X

attribute [local instance] bimodPreadditive Rotation.trace_additive

def cyclicFace (n : ℕ) : chains B P (n + 1) →ₗ[k] chains B P n :=
  Rotation.cyclic B p (word B P n).actLeft

/-- The boundary from degree n+1 to n. Its first summand includes all
the noncyclic faces, starting with the right action of the coefficient. -/
def boundary (n : ℕ) : chains B P (n + 1) →ₗ[k] chains B P n :=
  Linear.rightComp k (𝟙_ C) (d B P n).hom +
    (-1 : ℤ) ^ (n + 1) • cyclicFace B p P n

theorem boundary_apply (n : ℕ) (x : chains B P (n + 1)) :
    boundary B p P n x = x ≫ (d B P n).hom +
      (-1 : ℤ) ^ (n + 1) • Rotation.cyclic B p (word B P n).actLeft x := rfl

theorem trace_d (n : ℕ) (x : chains B P (n + 1)) :
    traceStep B p (word B P n)
      ((T).map (d B P (n + 1)) ((traceStep B p (word B P (n + 1))).symm x)) =
        boundary B p P n x := by
  rw [d_succ, Functor.map_add, Functor.map_zsmul, boundary_apply]
  change traceStep B p (word B P n) ((T).map ((stepFunctor B).map (d B P n))
      ((traceStep B p (word B P (n + 1))).symm x) +
    (-1 : ℤ) ^ (n + 1) • (T).map (last B (step B (word B P n)))
      ((traceStep B p (step B (word B P n))).symm x)) = _
  rw [map_add, map_zsmul, trace_step_map, trace_last]

theorem boundary_comp (n : ℕ) (x : chains B P (n + 1 + 1)) :
    boundary B p P n (boundary B p P (n + 1) x) = 0 := by
  rw [← trace_d, ← trace_d, LinearEquiv.symm_apply_apply, ← ModuleCat.comp_apply,
    ← Functor.map_comp, d_comp, Functor.map_zero]
  exact map_zero (traceStep B p (word B P n))

/-- The chain complex of invariant tensors for a bimodule coefficient. -/
def invariantComplex : ChainComplex (ModuleCat k) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of k (chains B P n))
    (fun n => ModuleCat.ofHom (boundary B p P n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (boundary_comp B p P n)))

variable [PreservesFiniteColimits (tensorLeft B)] [PreservesFiniteColimits (tensorRight B)]
attribute [local instance] bimodAbelian

/-- Isomorphism from the invariant complex to the trace of the bar resolution. -/
def comparison : invariantComplex B p P ≅
    ((T).mapHomologicalComplex _).obj (complex B P) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (traceStep B p (word B P n)).symm.toModuleIso) (by
      intro i j hij
      have e : j + 1 = i := hij
      subst i
      change _ ≫ (T).map ((complex B P).d (j + 1) j) = _ ≫ _
      rw [complex_d]
      simp only [invariantComplex, ChainComplex.of, ChainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (LinearEquiv.eq_symm_apply _).mpr (trace_d B p P j x))

end CatLib.Frobenius.Hochschild.Bar
