/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:16:37 +08:00
-/
module

public import CatLib.Modular.Transitive.Irreducible
public import CatLib.Modular.Transitive.Split
public import CatLib.Modular.Transitive.Decomposition
public import CatLib.FusionCategory.Grading.GeneratorIndex

/-! # Prime transitive modular categories have prime twist order -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ

namespace Action
variable (h : Action r)
include h

omit h in
theorem tensor_generator (p : Prime (⊤ : Sub)) (j : L) (ne : j ≠ u) : IsTensorGenerator j.rep := by
  apply (isTensorGenerator_iff_singleton ℂ j.rep).mpr
  rw [SimpleClass.of_rep,tensorGenerates_iff_generated]
  let A := ClosedSimpleClasses.generated ℂ ({j} : Set (L))
  have e : A = ⊤ := (p.2 A le_top).resolve_left (fun eq => ne (by
    have hj : j ∈ A := .of_mem (Set.mem_singleton j)
    rw [eq] at hj
    exact hj))
  intro i
  change i ∈ A
  rw [e];trivial

theorem no_rectangle (p : Prime (⊤ : Sub)) {i j : L} (ni : i ≠ u) (nj : j ≠ u)
    (eq : S i j * S u u = S i u * S u j) : False := by
  rw [sMatrix_swap r i u,sMatrix_vacuum_over,sMatrix_vacuum_over,sMatrix_vacuum_over,
    ribbonDimension_vacuum_over,mul_one] at eq
  change S i j = d i * d j at eq
  obtain ⟨σ,fp⟩ := h.perron
  let χ := (σ.toRingHom.comp (hopfLinkCharacter r i)).comp
      (grothendieckFusionEquiv ℂ).symm.toRingHom
  have ev (k : L) : χ (fusionObjectClass ℂ k.rep) = σ (S i k / d i) := by
    change σ (hopfLinkCharacter r i ((grothendieckFusionEquiv ℂ).symm _)) = _
    rw [← grothendieckFusionEquiv_of,RingEquiv.symm_apply_apply,← simpleBasis_apply,hopf]
  have val : χ (fusionObjectClass ℂ j.rep) = (fusionFPDim ℂ j.rep : ℂ) := by
    rw [ev,eq,mul_comm,
      mul_div_cancel_right₀ _ (ribbonSimpleDimension_ne_zero r i),fp]
  rw [fusionFPDim_eq_basedRing] at val
  have e := IsTensorGenerator.trivialKernel ℂ (tensor_generator p j nj) χ val
  apply ni
  apply column_fixed_label r h.modular
  intro k
  rw [sMatrix_vacuum_over,ribbonDimension_vacuum,div_one]
  apply σ.injective
  change σ (S i k / d i) = σ (d k)
  rw [fp,← ev]
  have w := e (fusionObjectClass ℂ k.rep)
  rw [fusionFPDim_eq_basedRing]
  exact w

theorem level_ne_one (ne : (⊤ : Sub) ≠ V) : N ≠ 1 := by
  intro e
  apply ne
  apply le_antisymm _ (trivial_le _)
  intro i _
  exact h.vacuum_twist (by simpa using (ribbonTwistLevel_dvd_iff r 1).mp (dvd_of_eq e) i)

/-- Ng–Wang–Zhang, Theorem 6.3. A composite level would split the Hopf
matrix into two factors whose product contains a rank-one rectangle
through the vacuum. Such a rectangle contradicts the tensor-generator
criterion after transporting dimensions to the Perron character. -/
theorem prime_level (p : Prime (⊤ : Sub)) : Nat.Prime N ∧ 5 ≤ N := by
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  suffices pr : Nat.Prime N from ⟨pr,(h.large_prime pr (dvd_refl _)).1⟩
  obtain ⟨q,hq,m,hm⟩ := Nat.exists_prime_and_dvd (h.level_ne_one p.1)
  by_cases e : m = 1
  · rwa [hm,e,mul_one]
  have mp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ ribbonTwistLevel_pos r : 0 < q*m)
  have cop := Nat.coprime_of_squarefree_mul (hm ▸ h.level_squarefree : Squarefree (q*m))
  have bad (n : ℕ) (lt : n < N) (pos : 0 < n) : ∃ i : L, (t i)⁻¹ ^ n ≠ 1 := by
    by_contra! a
    apply Nat.not_dvd_of_pos_of_lt pos lt
    apply (ribbonTwistLevel_dvd_iff r n).mpr
    intro i
    simpa only [inv_pow,inv_eq_one] using a i
  obtain ⟨ρ,hs,ht⟩ := exists_ribbon_projective_congruence r h.modular
  have nz (i j : L) : S i j ≠ 0 := by
    obtain ⟨σ,g,_⟩ := h.row i
    rw [g]
    exact mul_ne_zero ((map_ne_zero σ).mpr (ribbonSimpleDimension_ne_zero _ _))
      (ribbonSimpleDimension_ne_zero _ _)
  have lq : q < N := by
    have a := Nat.mul_lt_mul_of_pos_left (show 1 < m by omega) hq.pos
    rwa [mul_one,← hm] at a
  have lm : m < N := by
    have a := Nat.mul_lt_mul_of_pos_right hq.one_lt mp
    rwa [one_mul,← hm] at a
  obtain ⟨i,j,ni,nj,eq⟩ := (h.system ρ hs ht).rectangle hm cop
    (inv_injective.comp h.twist_injective) nz (show (t u)⁻¹ = 1 by rw [twistScalar_vacuum_over,inv_one])
    (bad q lq hq.pos) (bad m lm mp)
  exact (h.no_rectangle p ni nj eq).elim

end Action

end CatLib.Transitive
