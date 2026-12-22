/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:19:41 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Moments
public import CatLib.NumberTheory.InvolutionMoment

/-! # Enumerating the two candidate dimension rows at global dimension eight -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter
local notation "R" => Real.sqrt 2
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

private theorem pair_sq {I : Type*} (s : Finset I) (b : I → ℤ) (h : ∑ i ∈ s, b i^2 = 2) :
    ∃ j∈s, ∃ k∈s, j≠k ∧ (b j).natAbs=1 ∧ (b k).natAbs=1 ∧
      ∀ i∈s, i≠j → i≠k → b i=0 := by
  have t : ∑ i ∈ s, (b i).natAbs^2 = 2 := by
    apply Int.ofNat_injective
    simpa [sq,Int.natAbs_mul_self] using h
  simpa using two_rows_of_sum_square_two s (fun i => (b i).natAbs) t

private theorem second {I : Type*} [Fintype I] (a : I → ℤ) (u : I) (one : a u = 1)
    (h : ∑ i, a i ^ 2 = 2) :
    ∃ j, j ≠ u ∧ (a j).natAbs = 1 ∧ ∀ i, i ≠ u → i ≠ j → a i = 0 := by
  obtain ⟨j,_,k,_,ne,x,y,z⟩ := pair_sq _ a h
  by_cases e : u = j
  · subst j
    exact ⟨k,ne.symm,y,fun i => z i (Finset.mem_univ _)⟩
  have t : u = k := Classical.byContradiction fun w => one.symm.trans (z u (Finset.mem_univ _) e w) |>
    (by decide : (1:ℤ) ≠ 0)
  subst k
  exact ⟨j,ne,x,fun i a b => z i (Finset.mem_univ _) b a⟩

include hs in
theorem four_rows (dim : (∑ i, d i ^ 2) = (8:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ e : Fin 4 ≃ L, e 0 = fusionUnitClass ℂ ∧
      fusionFPDim ℂ (e 1).rep = 1+R ∧ fusionFPDim ℂ (e 2).rep = 1+R ∧
      (fusionFPDim ℂ (e 3).rep = 1 ∨ fusionFPDim ℂ (e 3).rep = 3+2*R) := by
  obtain ⟨a,b,eq,au,bu,sum,alt⟩ := eight_moments P hs dim nw
  let u := fusionUnitClass (C := C) ℂ
  obtain ⟨z,zu,az,zero⟩ := second a u au sum
  have mix : ∑ i, a i*b i = a z*b z := by
    apply Finset.sum_eq_single_of_mem z (Finset.mem_univ _)
    intro i _ h
    by_cases e : i = u
    · rw [e,bu,mul_zero]
    rw [zero i e h,zero_mul]
  rw [mix] at alt
  let S := (Finset.univ.erase u).erase z
  have pos (i : L) : 0 < (a i:ℝ)+b i*(1+R) := (fusionFPDim_rep_pos ℂ i).trans_eq (eq i)
  have pz := pos z
  have zcase : a z = 1 ∧ (b z = 0 ∨ b z = 2) := by
    have two : a z = 1 ∨ a z = -1 := by omega
    rcases two with w|w <;> rw [w] at alt pz ⊢ <;> norm_num at alt pz ⊢
    · tauto
    · have hn : (b z:ℝ) ≤ 0 := by exact_mod_cast (show b z ≤ 0 by omega)
      have := mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ 1+R by positivity)
      linarith
  rw [zcase.1,one_mul] at alt
  have sm : ∑ i ∈ S, b i^2 = 2 := by
    have e := Finset.sum_erase_add (Finset.univ.erase u) (fun i => b i^2)
      (Finset.mem_erase.mpr ⟨zu,Finset.mem_univ _⟩)
    have t := Finset.sum_erase_add Finset.univ (fun i => b i^2) (Finset.mem_univ u)
    change ∑ i ∈ S, b i^2 + b z^2 = _ at e
    rw [show b u = 0 from bu] at t
    rcases alt with ⟨h,k⟩|⟨h,k⟩ <;> rw [k] at e <;> linarith
  obtain ⟨x,hx,y,hy,xy,bx,by',other⟩ := pair_sq S b sm
  have outside (i : L) : i ∈ S ↔ i ≠ z ∧ i ≠ u := by simp [S]
  have val (i : L) (hi : i ∈ S) (bi : (b i).natAbs = 1) :
      fusionFPDim ℂ i.rep = 1+R := by
    obtain ⟨iz,iu⟩ := (outside i).mp hi
    have p := pos i
    rw [eq,zero i iu iz,Int.cast_zero,zero_add]
    have : b i = 1 ∨ b i = -1 := by omega
    rcases this with w|w
    · simp [w]
    rw [zero i iu iz,w] at p
    norm_num at p
    linarith [root_bounds.1]
  let l : Fin 4 → L := ![u,x,y,z]
  have inj : Function.Injective l := by
    obtain ⟨xz,xu⟩ := (outside x).mp hx
    obtain ⟨yz,yu⟩ := (outside y).mp hy
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [l,xz,xu,yz,yu,xy,zu,xz.symm,xu.symm,yz.symm,yu.symm,xy.symm,zu.symm] at h ⊢
  have surj : Function.Surjective l := by
    intro i
    by_cases iu : i = u
    · exact ⟨0,iu.symm⟩
    by_cases iz : i = z
    · exact ⟨3,iz.symm⟩
    by_cases ix : i = x
    · exact ⟨1,ix.symm⟩
    by_cases iy : i = y
    · exact ⟨2,iy.symm⟩
    have p := pos i
    simp [zero i iu iz,other i ((outside i).mpr ⟨iz,iu⟩) ix iy] at p
  refine ⟨Equiv.ofBijective l ⟨inj,surj⟩,rfl,val x hx bx,val y hy by',?_⟩
  change fusionFPDim ℂ z.rep = 1 ∨ fusionFPDim ℂ z.rep = 3+2*R
  rw [eq,zcase.1]
  rcases zcase.2 with e|e
  · simp [e]
  right
  rw [e]
  push_cast
  ring

end CatLib.SmallGlobal
