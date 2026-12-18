/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:15:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleAction

/-! # Simultaneous Galois conjugacy from one three-label orbit

The acting stage can have arbitrary rank. Expand the Perron vector
of the orbit in the conjugate basis and choose any nonzero coefficient.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
local notation "d" => IntrinsicSphericalization.simpleDimension C
variable (p : PivotalStructure C) (hs : p.IsSpherical) {i : SimpleClass C}
local notation "δ" => fun j : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep j)
local notation "f" => Perron.f

include hs in
theorem Triple.perron_conjugate (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a ∈ T n, σ (δ a) = (f a : ℂ) := by
  obtain ⟨σ,li⟩ := h.conjugates p hs motion
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![1,σ^2,(σ^2)^2]
  let E := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  let w (k : Fin 3) := (f (h.labels k) : ℂ)
  have nz : w ≠ 0 := by
    intro e
    exact (Complex.ofReal_ne_zero.mpr (Perron.pos (h.labels 0)).ne') (congrFun e 0)
  obtain ⟨k,hk⟩ := not_forall.mp (mt E.forall_coord_eq_zero_iff.mp nz)
  refine ⟨τ k,fun a ha => ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℂ := fun r j => product a (h.labels r) (h.labels j)
  have fp : M.mulVecLin w = (f a : ℂ) • w := by
    funext r
    change ∑ j, (product a (h.labels r) (h.labels j) : ℂ) * w j = (f a : ℂ) * w r
    have eq := Perron.row a (h.labels r)
    rw [h.sum ha (h.mem r) _ (by
      intro j e
      have z : Perron.N a (h.labels r) j = 0 := by
        unfold product at e
        unfold Perron.N
        exact_mod_cast e
      rw [z,zero_mul])] at eq
    rw [Fin.sum_univ_three]
    simp only [w,product,Int.cast_natCast,show h.labels 0 = x from rfl,
      show h.labels 1 = y from rfl,show h.labels 2 = z from rfl]
    simpa only [Perron.N,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
      using congrArg Complex.ofReal eq
  have eig (j : Fin 3) : M.mulVecLin (E j) = τ j (δ a) • E j := by
    simp only [E,coe_basisOfLinearIndependentOfCardEqFinrank]
    funext r
    change ∑ u, (product a (h.labels r) (h.labels u) : ℂ) * τ j (δ (h.labels u)) =
      τ j (δ a) * τ j (δ (h.labels r))
    simpa only [map_sum,map_mul,map_intCast] using congrArg (τ j) (h.row p ha r)
  have eigen : (E.coord k).comp M.mulVecLin = τ k (δ a) • E.coord k := by
    apply E.ext
    intro j
    rw [LinearMap.comp_apply,eig,map_smul,LinearMap.smul_apply]
    by_cases e : j = k
    · subst j; rfl
    simp [Basis.coord_apply,Ne.symm e]
  apply mul_right_cancel₀ hk
  have eq := LinearMap.congr_fun eigen w
  rw [LinearMap.comp_apply,fp,map_smul,LinearMap.smul_apply] at eq
  exact eq.symm

include hs in
theorem Triple.positive_stage (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2)) :
    ∃ σ : ℂ ≃+* ℂ, ∀ a ∈ T n, σ (d a ^ 2) = (f a : ℂ) ^ 2 := by
  obtain ⟨σ,eq⟩ := h.perron_conjugate p hs motion
  refine ⟨σ.toRingEquiv,fun a ha => ?_⟩
  change σ (d a ^ 2) = _
  rw [← pivotal_square p hs,map_pow,← eq a ha]

include hs in
theorem Triple.of_partial_dimension (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2))
    (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep) (j : I)
    (div : IsIntegral ℤ (mass f (T n) ^ 2 / Perron.partialDimension (T n) j j)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s j)) := by
  obtain ⟨σ,eq⟩ := h.positive_stage p hs motion
  exact Perron.of_partial_dimension n σ eq s j div

/- For a triple at the first adjoint stage, one automorphism works
on the squared norms of the entire ambient category. -/
include hs in
theorem Triple.first_conjugate (h : Triple 1 x y z) (motion : DyadicMotion (d i ^ 2)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a : I, σ (d a ^ 2) = (f a : ℂ) ^ 2 := by
  obtain ⟨σ,eq⟩ := h.perron_conjugate p hs motion
  refine ⟨σ,fun a => ?_⟩
  have pd : pivotalDimension ℂ p (fusionDualClass ℂ a).rep = pivotalDimension ℂ p a.rep :=
    (pivotalDimension_dual_conj p a).trans (sphericalDimension_real p hs a.rep)
  have dim : ∑ j : I, (N a.rep (fusionDualClass ℂ a).rep j.rep : ℂ) * δ j = d a ^ 2 := by
    rw [← pivotal_square p hs,sq]
    conv_rhs => rhs; rw [← pd]
    exact (pivotalDimension_sum_simples ℂ p (a.rep ⊗ (fusionDualClass ℂ a).rep)).symm.trans
      (pivotalDimension_tensor ℂ p a.rep (fusionDualClass ℂ a).rep)
  have r := Perron.row a (fusionDualClass ℂ a)
  rw [Perron.f_dual,← pow_two] at r
  rw [← dim,map_sum,← Complex.ofReal_pow,← r,Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  by_cases nz : N a.rep (fusionDualClass ℂ a).rep j.rep = 0
  · simp [nz,Perron.N]
  have occ : (B).Occurs a (fusionDualClass ℂ a) j :=
    (Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr nz)
  have mem : j ∈ T 1 := BasedRingData.Generated.of_mem ⟨a,Set.mem_univ _,occ⟩
  rw [map_mul,map_natCast,eq j mem,Perron.N,Complex.ofReal_mul,Complex.ofReal_natCast]

end PrimeOrbit
end CatLib.Frobenius.Tower
