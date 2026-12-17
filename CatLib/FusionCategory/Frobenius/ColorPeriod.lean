/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 00:43:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorHomology
public import CatLib.FusionCategory.Frobenius.BarPeriod

/-! # Detecting the support of a period by color dilations

The eigenvalue test on a functional gives a cycle representative
of the right content with the same period. No projection on a space
of cochains is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory Hochschild Hochschild.Bar HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type*} [AddCommGroup M] [Module ℂ M]

theorem eval_project (T : I → Module.End ℂ M) (h : Spans T)
    (c : I → ℕ) (ξ : M →ₗ[ℂ] ℂ) (he : ∀ i x, ξ (T i x) = (2 : ℂ) ^ c i • ξ x)
    (x : M) : ξ (project T h c x) = ξ x := by
  have hx : x ∈ iSup (space T) := by rw [show iSup (space T) = ⊤ from h]; exact Submodule.mem_top
  refine Submodule.iSup_induction (space T)
    (motive := fun y => ξ (project T h c y) = ξ y) hx ?_ ?_ ?_
  · intro d y hy
    by_cases hd : c = d
    · subst d; rw [project_fixed T h hy]
    rw [project_ne T h hd hy, map_zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
    have e := he i y
    rw [(mem_space T).mp hy i, map_smul, smul_eq_mul, smul_eq_mul] at e
    by_contra hn
    have heq := mul_right_cancel₀ (Ne.symm hn) e.symm
    apply hi
    apply (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
    exact_mod_cast heq
  · rw [map_zero]
  · intro a b ha hb
    rw [map_add, map_add, map_add, ha, hb]

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Abelian C] [MonoidalPreadditive C] [Linear ℂ C]
    (p : Rotation ℂ C)
local notation "P" => Bimod.regular (Mon.mk B)
local notation "K" => invariantComplex B p P

theorem classThree_mem (t : I → (K ⟶ K)) {c : I → ℕ} (x : ChainsThree B)
    (hx : boundary B p P 2 x = 0) (hc : x ∈ space (fun i => ((t i).f 3).hom) c) :
    classThree B p x hx ∈ space (fun i => (homologyMap (t i) 3).hom) c := by
  let S := invWindow B p
  let u := fun i => (shortComplexFunctor' _ _ 4 3 2).map (t i)
  let v := fun i => (shortComplexFunctor _ _ 3).map (t i)
  let j := ((K).isoSc' 4 3 2 (by simp) (by simp)).inv
  have e (i) : u i ≫ j = j ≫ v i := by
    exact ((natIsoSc' _ _ 4 3 2 (by simp) (by simp)).inv.naturality (t i))
  apply map_mem (fun i => (ShortComplex.homologyMap (u i)).hom)
    (fun i => (homologyMap (t i) 3).hom) (ShortComplex.homologyMap j).hom _
    (class_mem (S := S) u (x := x) hx hc)
  intro i z
  change ShortComplex.homologyMap j (ShortComplex.homologyMap (u i) z) =
    ShortComplex.homologyMap (v i) (ShortComplex.homologyMap j z)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ShortComplex.homologyMap_comp,
    ← ShortComplex.homologyMap_comp, e]

theorem supported_of_eigen (t : I → (K ⟶ K))
    (h : Spans (fun i => ((t i).f 3).hom)) (c : I → ℕ)
    (ξ : ChainsThree B →ₗ[ℂ] ℂ)
    (he : ∀ i (x : ChainsThree B), ξ ((t i).f 3 x) = (2 : ℂ) ^ c i • ξ x) :
    Supported B p (space (fun i => (homologyMap (t i) 3).hom) c) ξ := by
  intro z hz
  let T := fun i => ((t i).f 3).hom
  let w := project T h c z
  have hw : boundary B p P 2 w = 0 := by
    refine project_ker T (fun i => ((t i).f 2).hom) h (boundary B p P 2) ?_ hz c
    intro i x
    have hc := (t i).comm 3 2
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hc) x
  exact ⟨w,hw,classThree_mem B p t w hw (project_mem T h c z), eval_project T h c ξ he z⟩

end CatLib.Frobenius.ColoredBraid.Dilation
