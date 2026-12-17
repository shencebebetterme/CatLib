/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:21:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HighRigidity

/-! # Extending periods from a single content by zero -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid.Dilation
open CategoryTheory MonoidalCategory MonObj Limits Hochschild BraidCoinvariants BraidCoinvariants.IndAlgebra
open scoped IndTensor Classical
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
    tensorRight_isLeftAdjoint_ind homologyModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096


section Linear
variable {I M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (T : I → Module.End ℂ M) (U : I → Module.End ℂ N)

theorem project_natural (ht : Spans T) (hu : Spans U)
    (f : M →ₗ[ℂ] N) (hf : ∀ i x, f (T i x) = U i (f x))
    (c : I → ℕ) (x : M) : project U hu c (f x) = f (project T ht c x) := by
  have hx : x ∈ iSup (space T) := by rw [show iSup (space T) = ⊤ from ht]; exact Submodule.mem_top
  refine Submodule.iSup_induction (space T)
    (motive := fun x => project U hu c (f x) = f (project T ht c x)) hx ?_ ?_ ?_
  · intro d z hz
    have h := map_mem T U f hf hz
    by_cases he : c = d
    · subst d; rw [project_fixed T ht hz,project_fixed U hu h]
    rw [project_ne T ht he hz,project_ne U hu he h,map_zero]
  · simp only [map_zero]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]

theorem project_eigen (h : Spans T) (c : I → ℕ) (i : I) (x : M) :
    project T h c (T i x) = (2 : ℂ) ^ c i • project T h c x := by
  have hx : x ∈ iSup (space T) := by rw [show iSup (space T) = ⊤ from h]; exact Submodule.mem_top
  refine Submodule.iSup_induction (space T)
    (motive := fun x => project T h c (T i x) = (2 : ℂ) ^ c i • project T h c x) hx ?_ ?_ ?_
  · intro d z hz
    rw [(mem_space T).mp hz i,map_smul]
    by_cases he : c = d
    · rw [he]
    rw [project_ne T h he hz,smul_zero,smul_zero]
  · simp only [map_zero,smul_zero]
  · intro x y hx hy
    rw [map_add,map_add,map_add,smul_add,hx,hy]

theorem project_stable (h : Spans T) (S : Submodule ℂ M)
    (hs : ∀ i x, x ∈ S → T i x ∈ S) (c : I → ℕ) {x : M} (hx : x ∈ S) :
    project T h c x ∈ S := by
  let u (i : I) := S.mapQ S (T i) (fun _ hv => hs _ _ hv)
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (project_ker T u h S.mkQ (fun _ _ => rfl) ((Submodule.Quotient.mk_eq_zero S).mpr hx) c)

end Linear

variable {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C)
local notation "B" => total (⨁ F)
local notation "R" => Bimod.regular (Mon.mk B)

abbrev chainScale (j : ℕ) (i : I) := ((onChains F p i).f j).hom

theorem chainScale_spans (j : ℕ) : Spans (chainScale F p j) :=
  spans_word F j (𝟙_ C)

def separate : Submodule ℂ (ChainsThree B) :=
  Submodule.span ℂ {z | ∃ a b d e : 𝟙_ (Ind C) ⟶ B, z = pair (pair (pair a b) d) e}

theorem scale_separate (i : I) (x : ChainsThree B) (hx : x ∈ separate F) :
    chainScale F p 3 i x ∈ separate F := by
  apply Submodule.span_induction (p := fun x _ => chainScale F p 3 i x ∈ separate F)
    _ _ _ _ hx
  · rintro z ⟨a,b,d,e,rfl⟩
    apply Submodule.subset_span
    let s := scale F i
    refine ⟨a ≫ s,b ≫ s,d ≫ s,e ≫ s,?_⟩
    change pair (pair (pair a b) d) e ≫ (((s ⊗ₘ s) ⊗ₘ s) ⊗ₘ s) = _
    simp only [Hochschild.pair,Category.assoc,tensorHom_comp_tensorHom]
  · rw [map_zero]; exact (separate F).zero_mem
  · intro u v _ _ hu hv
    rw [map_add]; exact (separate F).add_mem hu hv
  · intro c u _ hu
    rw [map_smul]; exact (separate F).smul_mem c hu

/-- Tests on the indicated multidegree alone. Values of the
functional in other contents are discarded. -/
structure LocalPeriod (c : I → ℕ) where
  value : ChainsThree B →ₗ[ℂ] ℂ
  five : ∀ f ∈ space (chainScale F p 4) c,
    value (Bar.boundary B (indRotation p) R 3 f) = 0
  columns : ∀ x ∈ space (chainScale F p 3) c, x ∈ separate F → value x = 0

def LocalPeriod.extend {c : I → ℕ} (u : LocalPeriod F p c) : Period F p c where
  integral := u.value.comp (project _ (chainScale_spans F p 3) c)
  support := by
    intro i x
    change u.value (project _ (chainScale_spans F p 3) c (chainScale F p 3 i x)) = _
    rw [project_eigen,map_smul]
    rfl
  pentagon := by
    intro f
    let d := Bar.boundary B (indRotation p) R 3
    have nat (i : I) (x) : d (chainScale F p 4 i x) = chainScale F p 3 i (d x) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((onChains F p i).comm 4 3)) x
    have h := (congrArg u.value (project_natural _ _ (chainScale_spans F p 4)
      (chainScale_spans F p 3) d nat c f)).trans
        (u.five _ (project_mem _ (chainScale_spans F p 4) c f))
    change (u.value.comp (project _ (chainScale_spans F p 3) c))
      (Bar.boundary B (indRotation p) R 3 f) = 0 at h
    rw [Bar.boundary_four,map_add,map_sub,map_add,map_sub] at h
    exact h
  ordinary := by
    intro a b d e
    apply u.columns _ (project_mem _ (chainScale_spans F p 3) c _)
    exact project_stable _ _ (separate F) (scale_separate F p) c
      (Submodule.subset_span ⟨a,b,d,e,rfl⟩)

end CatLib.Frobenius.ColoredBraid.Dilation
