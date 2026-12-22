/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:14:47 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Quadratic

/-! # The two Perron weights and their multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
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

local notation "χ" => GrothendieckRing C →+* ℂ

private theorem pair_bound {I : Type*} [Fintype I] (u : I → (χ)) (inj : Function.Injective u)
    (w : I → ℝ) (hw : ∀ i, (w i:ℂ) * dualCodegree (u i) = 8)
    (g h : χ) (ne : g ≠ h) (sep : ∀ i, u i ≠ g ∧ u i ≠ h)
    (x y : ℝ) (a : (x:ℂ) * dualCodegree g = 8) (b : (y:ℂ) * dualCodegree h = 8) :
    ∑ i, w i + (x+y) ≤ 8 := by
  let z := Sum.elim u ![g,h]
  have diff : Function.Injective z := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (inj e)
    · fin_cases j
      · exact ((sep i).1 e).elim
      · exact ((sep i).2 e).elim
    · fin_cases i
      · exact ((sep j).1 e.symm).elim
      · exact ((sep j).2 e.symm).elim
    · fin_cases i <;> fin_cases j <;> simp_all [z,Ne.symm ne]
  have low := character_bound z diff (Sum.elim w ![x,y]) 8 (by
    rintro (i|i)
    · simpa [z] using hw i
    · fin_cases i
      · simpa [z] using a
      · simpa [z] using b)
  simpa [Fintype.sum_sum_type,Fin.sum_univ_two] using low

variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (8:ℂ))
    (τ : ℂ ≃+* ℂ) (move : τ (fusionGlobalFPDim (C := C) ℂ : ℂ) ≠ (fusionGlobalFPDim (C := C) ℂ : ℂ))
include hs dim move

theorem weight_upper {x y : ℝ} (a : (x:ℂ)*F = 8) (b : (y:ℂ)*τ F = 8) :
    x+y ≤ 6 := by
  let φ := pivotalCharacter P
  let u := ![φ,τ.toRingHom.comp φ]
  have du (i : Fin 2) : dualCodegree (u i) = 8 := by
    fin_cases i
    · exact (dualCodegree_conjugate_pivotal P hs (RingEquiv.refl ℂ)).trans dim
    · exact (dualCodegree_conjugate_pivotal P hs τ).trans (by rw [dim,map_ofNat])
  have neq : τ.toRingHom.comp φ ≠ φ := fun e =>
    move (agree_on_perron P hs τ.toRatAlgEquiv AlgEquiv.refl e)
  have inj : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (neq h.symm).elim
    · exact (neq h).elim
    · rfl
  have nf : F ≠ 8 := fun e => move (by rw [e,map_ofNat])
  have ng : τ F ≠ 8 := fun e => nf (τ.injective (e.trans (map_ofNat τ 8).symm))
  have df : dualCodegree f = F := fp_degree (RingEquiv.refl ℂ)
  have dg := fp_degree (C := C) τ
  have l := pair_bound u inj (fun _ => 1) (by intro i; rw [Complex.ofReal_one,one_mul,du]) f (τ.toRingHom.comp f)
    (fun e => move (dg.symm.trans ((congrArg dualCodegree e.symm).trans df)))
    (fun i => ⟨fun e => nf (df.symm.trans ((congrArg dualCodegree e.symm).trans (du i))),
      fun e => ng (dg.symm.trans ((congrArg dualCodegree e.symm).trans (du i)))⟩)
    x y (by rw [df,a]) (by rw [dg,b])
  norm_num at l
  linarith

theorem weight_unique {x y : ℝ} (a : (x:ℂ)*F = 8) (b : (y:ℂ)*τ F = 8)
    (low : 4 ≤ x+y) (σ : ℂ ≃+* ℂ) (fix : σ F = F) :
    σ.toRingHom.comp f = f := by
  by_contra ne
  let φ := pivotalCharacter P
  let g := σ.toRingHom.comp f
  let u : Fin 3 → (χ) := ![φ,f,g]
  have df : dualCodegree f = F := fp_degree (RingEquiv.refl ℂ)
  have dg : dualCodegree g = F := (fp_degree σ).trans fix
  have dp : dualCodegree φ = 8 :=
    (dualCodegree_conjugate_pivotal P hs (RingEquiv.refl ℂ)).trans dim
  have nf : F ≠ 8 := fun e => move (by rw [e,map_ofNat])
  have ng : τ F ≠ 8 := fun e => nf (τ.injective (e.trans (map_ofNat τ 8).symm))
  have h₁ : f ≠ φ := fun e => nf (df.symm.trans ((congrArg dualCodegree e).trans dp))
  have h₂ : g ≠ φ := fun e => nf (dg.symm.trans ((congrArg dualCodegree e).trans dp))
  have h₃ : g ≠ f := ne
  have inj : Function.Injective u := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h₁ h.symm).elim
    · exact (h₂ h.symm).elim
    · exact (h₁ h).elim
    · rfl
    · exact (h₃ h.symm).elim
    · exact (h₂ h).elim
    · exact (h₃ h).elim
    · rfl
  have sep (i : Fin 3) : dualCodegree (u i) ≠ τ F := by
    fin_cases i
    · exact fun h => ng (h.symm.trans dp)
    · exact fun h => move (h.symm.trans df)
    · exact fun h => move (h.symm.trans dg)
  have dt := fp_degree (C := C) τ
  have dt' : dualCodegree (τ.toRingHom.comp g) = τ F := (fp_degree (σ.trans τ)).trans
    (congrArg τ fix)
  have neq : τ.toRingHom.comp f ≠ τ.toRingHom.comp g := fun e =>
    ne (RingHom.ext fun t => τ.injective (DFunLike.congr_fun e.symm t))
  have l := pair_bound u inj ![1,x,x] (by
    intro i
    fin_cases i
    · exact (one_mul _).trans dp
    · exact (congrArg ((x:ℂ)*·) df).trans a
    · exact (congrArg ((x:ℂ)*·) dg).trans a)
    _ _ neq (fun i => ⟨fun e => sep i ((congrArg dualCodegree e).trans dt),
      fun e => sep i ((congrArg dualCodegree e).trans dt')⟩) y y
    (by rw [dt,b]) (by rw [dt',b])
  simp [Fin.sum_univ_three] at l
  linarith

end CatLib.SmallGlobal
