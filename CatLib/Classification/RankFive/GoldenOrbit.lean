/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:17:08 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GoldenCoordinates
public import CatLib.FusionRing.Table.CodegreeMatrix
public import CatLib.Models.RankFive.Verification

/-!
# The rank-five orbit with Perron dimensions `1,1,2φ,φ²,φ²`

The two labels of dimension `φ²` cannot be dual to one another. Comparing
the two integral coordinates forces their tensor product to contain
exactly one of them. Self-duality then determines every coefficient up
to the choice of which member of the pair occurs in its own square.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.GoldenOrbit
open scoped goldenRatio
set_option maxHeartbeats 1000000

/-- Integral coordinates of the orbit dimensions in the basis `1,φ`. -/
def constantPart : Fin 5 → ℕ := ![1,1,0,1,1]
def goldenPart : Fin 5 → ℕ := ![0,0,2,1,1]

/-- Dimensions in the numbering of the transparent involution. -/
def dims (i : Fin 5) : ℝ := constantPart i + goldenPart i * φ

theorem dims_eq : dims = ![1,1,2*φ,φ^2,φ^2] := by
  funext i
  fin_cases i <;> simp [dims,constantPart,goldenPart,Real.goldenRatio_sq,add_comm]

variable {t : FusionTable 5} {d : Fin 5 → Fin 5} (h : t.Laws 0 d)
    (m : t.DimensionCharacter dims)

include h m in
private theorem self_dual : d = id := by
  have d0 : d 0 = 0 := by simpa using (h.coeff_unit 0 0).symm.trans (h.leftUnit 0 0)
  have same (i : Fin 5) : goldenPart (d i) = goldenPart i := by
    apply (GoldenRatio.coeff_nat (a := constantPart (d i)) (c := constantPart i) _).2
    change dims (d i) = dims i
    rw [← m.fpDim_eq,← m.fpDim_eq,h.fpDim_dual]
  have perm : Function.Injective d := (show Function.Involutive d from h.dual_involutive).injective
  have d1 : d 1 = 1 := by
    have ne := perm.ne (show (1:Fin 5) ≠ 0 by decide)
    rw [d0] at ne
    exact (by decide : ∀ i, i ≠ 0 → goldenPart i = goldenPart 1 → i = 1) _ ne (same 1)
  have d2 : d 2 = 2 := (by decide : ∀ i, goldenPart i = goldenPart 2 → i = 2) _ (same 2)
  have d3 : d 3 = 3 := by
    rcases (by decide : ∀ i, goldenPart i = goldenPart 3 → i = 3 ∨ i = 4) _ (same 3) with yes|no
    · exact yes
    have d4 : d 4 = 3 := no ▸ h.dual_involutive 3
    have coord := FusionTable.golden_coordinates (t := t) constantPart goldenPart m.2 3 4
    have pair := h.dual_mul 3 4 3
    rw [no,d4] at pair
    simp [constantPart,goldenPart,Fin.sum_univ_five] at coord
    omega
  have d4 : d 4 = 4 := by
    have ne := perm.ne (show (4:Fin 5) ≠ 3 by decide)
    rw [d3] at ne
    exact (by decide : ∀ i, i ≠ 3 → goldenPart i = goldenPart 4 → i = 4) _ ne (same 4)
  funext i
  fin_cases i <;> assumption

include h m in
private theorem coefficients (swap : 0 < t 1 3 4) :
    t 1 1 1 = 0 ∧ t 1 1 2 = 0 ∧ t 1 1 3 = 0 ∧ t 1 1 4 = 0 ∧
    t 1 2 2 = 1 ∧ t 1 2 3 = 0 ∧ t 1 2 4 = 0 ∧
    t 1 3 3 = 0 ∧ t 1 3 4 = 1 ∧ t 1 4 4 = 0 ∧
    t 2 2 2 = 1 ∧ t 2 2 3 = 1 ∧ t 2 2 4 = 1 ∧
    t 2 3 3 = 1 ∧ t 2 3 4 = 1 ∧ t 2 4 4 = 1 ∧
    (t 3 3 3 = 1 ∧ t 3 3 4 = 0 ∧ t 3 4 4 = 1 ∧ t 4 4 4 = 0 ∨
      t 3 3 3 = 0 ∧ t 3 3 4 = 1 ∧ t 3 4 4 = 0 ∧ t 4 4 4 = 1) := by
  have sd := self_dual h m
  subst d
  have l (i j k : Fin 5) : t i j k = t j i k := h.dual_mul i j k
  have r (i j k : Fin 5) : t i j k = t i k j := h.reciprocity i j k
  have coord := FusionTable.golden_coordinates (t := t) constantPart goldenPart m.2
  have g11 := coord 1 1
  have g12 := coord 1 2
  have g13 := coord 1 3
  have g14 := coord 1 4
  have g22 := coord 2 2
  have g23 := coord 2 3
  have g24 := coord 2 4
  have g33 := coord 3 3
  have g34 := coord 3 4
  have g44 := coord 4 4
  simp [constantPart,goldenPart,Fin.sum_univ_five,h.leftUnit,l,r] at g11 g12 g13 g14 g22 g23 g24 g33 g34 g44 swap ⊢
  omega

include h m in
/-- If the nonidentity invertible exchanges the last two labels, then
the table is the adjoint SU(2) rule at level eight. -/
theorem classification (swap : 0 < t 1 3 4) :
    FusionTable.Relabels t (table .adjointSU2Level8) := by
  obtain ⟨c111,c112,c113,c114,c122,c123,c124,c133,c134,c144,
      c222,c223,c224,c233,c234,c244,last⟩ := coefficients h m swap
  have sd := self_dual h m
  subst d
  have l (i j k : Fin 5) : t i j k = t j i k := h.dual_mul i j k
  have r (i j k : Fin 5) : t i j k = t i k j := h.reciprocity i j k
  refine ⟨if t 3 3 3 = 1 then (Equiv.swap 3 4).trans (Equiv.swap 1 4) else Equiv.swap 1 4,?_⟩
  intro i j k
  rcases last with ⟨c333,c334,c344,c444⟩|⟨c333,c334,c344,c444⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [l,r,h.leftUnit,h.rightUnit,h.coeff_unit,c111,c112,c113,c114,c122,c123,c124,c133,c134,c144,
        c222,c223,c224,c233,c234,c244,c333,c334,c344,c444] <;> decide +kernel

/-- After relabeling, these are the Perron dimensions of the actual
level-eight adjoint rule. -/
theorem character :
    (table .adjointSU2Level8).DimensionCharacter (dims ∘ Equiv.swap 1 4) := by
  let p := Equiv.swap (1 : Fin 5) 4
  exact FusionTable.dimensionCharacter_golden (t := table .adjointSU2Level8)
    (constantPart ∘ p) (goldenPart ∘ p) (by decide +kernel) (by decide +kernel)

/-- Perron dimension of the fixed simple in the catalog numbering. -/
theorem fixed_dimension : (table .adjointSU2Level8).fpDim 2 = 2 * φ := by
  rw [character.fpDim_eq,dims_eq]
  norm_num [Equiv.swap_apply_def]

theorem global_dimension : (table .adjointSU2Level8).globalFPDim = 15 + 5 * Real.sqrt 5 := by
  rw [character.globalFPDim_eq,dims_eq,Fin.sum_univ_five]
  norm_num [Equiv.swap_apply_def,Real.goldenRatio_sq]
  ring_nf
  norm_num [Real.goldenRatio]
  ring

end CatLib.RankFive.GoldenOrbit
