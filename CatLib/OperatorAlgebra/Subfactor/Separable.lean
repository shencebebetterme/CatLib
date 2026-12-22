/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:08:00 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Canonical
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Separable

/-! # A separable canonical algebra from the index element -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

namespace Basis
variable {P} (B : Basis P)

def otherUnit : 𝟭 (ModuleCat.{0} M) ⟶ P.res ⋙ P.coind :=
  (ModuleCat.restrictCoextendScalarsAdj P.ι.toRingHom).unit

theorem loop : otherUnit (P:=P) ≫ B.adjunction.counit =
    (B.index : ℂ) • 𝟙 (𝟭 (ModuleCat.{0} M)) := by
  apply NatTrans.ext
  funext Y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change ∑ i, star (B.b i) • B.b i • y = algebraMap ℂ M (B.index : ℂ) • y
  simp_rw [← mul_smul,← Finset.sum_smul]
  change B.element • y = _
  rw [B.element_index,Algebra.smul_def,mul_one]

def sectionMap : 𝟭 (ModuleCat.{0} M) ⟶ P.res ⋙ P.coind :=
  (B.index : ℂ)⁻¹ • otherUnit

theorem section_comp : B.sectionMap ≫ B.adjunction.counit = 𝟙 _ := by
  have nz : (B.index : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.positive.ne'
  rw [sectionMap,Linear.smul_comp,B.loop,smul_smul,inv_mul_cancel₀ nz,one_smul]

@[instance_reducible] def algebra : MonObj B.canonical := by
  let : MonObj B.functor := monadAlg B.adjunction B.functor.property
  exact (evaluation ℂ N).monObjObj B.functor

theorem separable : letI := B.algebra; IsSeparableAlgebraObject B.canonical := by
  let : MonObj B.functor := monadAlg B.adjunction B.functor.property
  have h : IsSeparableAlgebraObject B.functor :=
    separable_monad B.adjunction B.functor.property B.sectionMap B.section_comp
  exact h.map (evaluation ℂ N) B.functor

end Basis

end CatLib.Subfactor
