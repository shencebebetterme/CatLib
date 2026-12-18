/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:57:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SecondPiece

/-! # An escape from a deeper pair already in the cube

For a self-dual generator, failure of divisibility makes a two-label
left orbit closed under right multiplication by the same stage.
If the odd component is larger, the first departure can be taken in
the cube. Its intermediate simple lies outside the preceding stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "γ" => fusionUniversalGrading ℂ C

theorem dual_stable_pair {n : ℕ} {x y : I} (pair : piece C n x = {x,y})
    (dx : δ x = x) (dy : δ y = y) (i : I) :
    δ i ∈ piece C n x ↔ i ∈ piece C n x := by
  rw [pair]
  have inj := (fusionDualClass_involutive (C := C) ℂ).injective
  change δ i = x ∨ δ i = y ↔ i = x ∨ i = y
  have a : δ i = x ↔ i = x := by simpa only [dx] using (show δ i = δ x ↔ i = x from inj.eq_iff)
  have b : δ i = y ↔ i = y := by simpa only [dy] using (show δ i = δ y ↔ i = y from inj.eq_iff)
  rw [a,b]

theorem pair_cube_escape (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : I} (gen : IsTensorGenerator x.rep) (dx : δ x = x)
    (odd : (γ).degree x ≠ 1) (pair : piece C (n+1) x = {x,y})
    (larger : ¬ piece C 1 x ⊆ piece C (n+1) x)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ a ∈ T 1, a ∉ T n ∧ (B).Occurs x x a ∧ (B).Occurs a x x ∧
      ∃ z ∉ piece C (n+1) x, (B).Occurs a x z := by
  have dual := dual_stable_pair pair dx (pair_dual s pair dx fail)
  have start := (overlap_self (n+1) (n+1) x).1
  by_contra h
  apply larger
  apply odd_subset x gen odd _ start _ dx
  intro a ha j hj z az
  have loop : (B).Occurs a x x := ((B).occurs_right_dual a x x).mpr
    (by change (B).Occurs x (δ x) a; rwa [dx])
  have t : a ∈ T 1 := BasedRingData.Generated.of_mem
    ⟨x,Set.mem_univ _,by change (B).Occurs x (δ x) a; rwa [dx]⟩
  obtain ⟨b,hb,bx⟩ := (dual j).mpr hj
  have xb := ((B).occurs_dual ..).mpr bx
  change (B).Occurs (δ x) (δ b) (δ (δ j)) at xb
  rw [dx,fusionDualClass_involutive (C := C) ℂ j] at xb
  obtain ⟨i,ai,iz⟩ := ((B).occurs_assoc a x (δ b) z).mpr ⟨j,xb,az⟩
  have inside : i ∈ piece C (n+1) x := by
    by_cases mem : a ∈ T n
    · exact square_fixes dx ha mem start ai
    exact Classical.byContradiction fun no => h ⟨a,t,mem,ha,loop,i,no,ai⟩
  apply (dual z).mp
  refine trans (B) (closed_stage (B) (n+1)) ((dual i).mpr inside) ⟨b,hb,?_⟩
  have iz' := ((B).occurs_dual ..).mpr iz
  change (B).Occurs (δ (δ b)) (δ i) (δ z) at iz'
  rwa [fusionDualClass_involutive (C := C) ℂ b] at iz'

end CatLib.Frobenius.Tower
