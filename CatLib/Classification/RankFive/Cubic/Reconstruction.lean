/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:09:45 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Case
public import CatLib.Classification.RankFive.Cubic.Labels
public import CatLib.Classification.RankFive.Cubic.Multiplication
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Recovering the adjoint SU(3) level-four table in the cubic case -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

namespace Case

/-- A spectral recognition criterion. The labels in the registry
are recovered up to exchange of the two dual simples. -/
theorem reconstruct (P : Case C) {w : Triple} (m : P.F.order.Minimal w)
    (spec : P.r = 7 ∧ P.t = 7 ∧ tr (P.F.vector D) = 42 ∧ CyclicCubic.norm (P.F.vector D) = 343 ∧
      spread w = 7) :
    FusionTable.Relabels (categoryRule ℂ C) (table .adjointSU3Level4) := by
  obtain ⟨r,t,h,k,s⟩ := spec
  have three : ¬(P.r = 3 ∧ P.t = 3) := by omega
  let A := P.orbit three
  have period : (Nat.lcm P.r P.t : ℝ) = 7 := by rw [r,t]; norm_num
  have weight : (Census.mass P.r P.t : ℝ) = 5 := by rw [r,t]; norm_num [Census.mass]
  have trace : tr A.scaled = 6 := by
    change tr A.values = 42 at h
    rw [A.scale_trace,period] at h
    linarith
  have prod : CyclicCubic.norm A.scaled = 1 := by
    change CyclicCubic.norm A.values = 343 at k
    rw [A.scale_norm,period] at k
    linarith
  have normalized (i : Fin 3) : 7*A.scaled i = P.F.vector D i := by
    rw [Orbit.scaled,period]
    change 7 * (P.F.vector D i / 7) = _
    ring
  let B : Seventh P.F.order :=
    ⟨A.scaled,P.scaled_mem three,trace,by rw [A.middle_eq,prod,weight,mul_one],prod,
      by linarith [normalized 0,P.big]⟩
  have diag (i : Fin 3) : ∑ a : I, column P.F a i ^ 2 = 7*B.v i := by
    change _ = 7*A.scaled i
    rw [normalized]
    simpa only [sq,ite_true] using gram P.F P.pu i i
  have large (i : I) (hi : i ≠ fusionUnitClass ℂ) : 2 < column P.F i 0 := by
    rw [column_zero]
    exact perfect_gt_two P.rank P.perfect (by rw [P.deg]; decide) i hi
  obtain ⟨e,u,f,g,x,y⟩ := B.labels m s P.rank (fusionUnitClass ℂ) (column P.F)
    (column_mem P.F P.pu) (column_unit P.F) large diag
  have dim : (categoryTable ℂ e).fpDim = dimensions (B.root 0) := by
    funext i
    rw [categoryTable_fpDim,← column_zero P.F]
    fin_cases i
    · change column P.F (e 0) 0 = 1
      rw [u,column_unit,Pi.one_apply]
    · exact f
    · exact g
    · exact x
    · exact y
  have laws := categoryTable_laws ℂ e
  rw [← u,e.symm_apply_apply] at laws
  rw [← B.table_eq laws dim]
  exact (categoryTable_relabels ℂ e).symm

end Case

end CatLib.RankFive.Cubic
