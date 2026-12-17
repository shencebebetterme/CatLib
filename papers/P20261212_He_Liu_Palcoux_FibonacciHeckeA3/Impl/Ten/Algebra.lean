/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Cells

/-! # The connected separable algebra of Theorem 9.1

A realization of the vertex coordinates in the Hecke category specifies
no algebra. The construction below supplies its unit and multiplication,
checks the equations and proves simplicity of the regular module. In
particular the proof of separability uses no pivotal sign convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen
open CategoryTheory MonoidalCategory Limits AlgebraBlocks MonObj
open scoped goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {P Q : C}

/-- The positive solution in the right-hand table of §9. -/
def positive : Channels ℂ := solution (φ : ℂ) 1 (Real.sqrt φ)

theorem positive_associative : Associative (φ : ℂ) positive :=
  (theorem9_1_channels _).mpr ⟨1, (Real.sqrt φ), .inl rfl, .inl rfl, rfl⟩

/-- The carrier `𝟙 ⊕ P ⊕ Q`. -/
abbrev carrier (P Q : C) : C := ⨁ summands P Q

def frame (P Q : C) : Frame (summands P Q) (carrier P Q) := Frame.ofIso (Iso.refl _)

theorem simple_summands [Simple P] [Simple Q] (i : Fin 3) : Simple (summands P Q i) := by
  fin_cases i
  · exact FusionCategory.simpleUnit ℂ
  · exact inferInstanceAs (Simple P)
  · exact inferInstanceAs (Simple Q)

theorem from_unit_zero [Simple P] [Simple Q] (dp : 1 < fusionFPDim ℂ P)
    (dq : 1 < fusionFPDim ℂ Q) (i : Fin 3) (hi : i ≠ 0)
    (g : summands P Q 0 ⟶ summands P Q i) : g = 0 := by
  let := simple_summands (P := P) (Q := Q)
  by_contra nz
  let : IsIso g := isIso_of_hom_simple nz
  have h : 1 = fusionFPDim ℂ (summands P Q i) :=
    (fusionFPDim_unit (C := C) ℂ).symm.trans (fusionFPDim_iso ℂ (asIso g))
  fin_cases i
  · exact hi rfl
  · exact dp.ne h
  · exact dq.ne h

namespace Vertices.Cells

variable {v : Vertices P Q} (D : v.Cells)

include D in
theorem capP_ne_zero : v.capP ≠ 0 := by
  intro z
  have h := D.block1110.L_c_capP
  rw [z, comp_zero, map_zero] at h
  exact zero_ne_one (α := ℂ) (congrFun h 0)

include D in
theorem capQ_ne_zero : v.capQ ≠ 0 := by
  intro z
  have h := D.block2220.R_j_capQ
  rw [z, comp_zero, comp_zero, map_zero] at h
  exact zero_ne_one (α := ℂ) (congrFun h 0)

/-- An actual associative algebra, constructed from the vertices, for
every solution of the normalized coordinate equations. -/
def algebraOf (x : Channels ℂ) (hx : Associative (φ : ℂ) x) : Mon C :=
  let F := frame P Q
  let _ := F.algebra (unitIso P Q) (v.table x) (v.left F x) (v.right F x)
    ((D.equations_iff v x).mpr hx)
  Mon.mk (carrier P Q)

/-- The unit and product of the constructed algebra have precisely the
specified channels. -/
theorem product (x : Channels ℂ) (hx : Associative (φ : ℂ) x) :
    (frame P Q).table μ[(D.algebraOf x hx).X] = v.table x :=
  (frame P Q).table_assemble _

/-- The multiplication used in Theorem 9.1. -/
def algebra : Mon C := D.algebraOf positive positive_associative

theorem connected_separable [Simple P] [Simple Q] (dp : 1 < fusionFPDim ℂ P)
    (dq : 1 < fusionFPDim ℂ Q) :
    Module.finrank ℂ (𝟙_ C ⟶ D.algebra.X) = 1 ∧ IsSeparableAlgebraObject D.algebra.X := by
  let := simple_summands (P := P) (Q := Q)
  let F : Frame (summands P Q) D.algebra.X := frame P Q
  have prod : F.table μ[D.algebra.X] = v.table positive := D.product positive positive_associative
  let : Simple (RightModules.regular D.algebra.X) :=
    F.simple_regular ℂ (unitIso P Q) (by
      change F.inc 0 = 𝟙 _ ≫ 𝟙 _ ≫ F.inc 0
      simp) (from_unit_zero dp dq)
      (by rw [prod]; exact v.caps positive D.capP_ne_zero D.capQ_ne_zero)
      (by rw [prod]; exact v.cross positive)
  exact ⟨Frobenius.connected_of_simple_regular ℂ _, Frobenius.separable_of_simple_regular ℂ _⟩

end Vertices.Cells
end CatLib.MoritaClassification.RankTen
