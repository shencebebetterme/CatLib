/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:10:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleMinor

/-! # Scalar or moving on three labels

The three Galois translates form a basis on a three-label orbit.
Every actor fixed by the squared automorphism must act by a scalar.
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

def Triple.labels (_ : Triple n x y z) : Fin 3 → I := ![x,y,z]

theorem Triple.mem (h : Triple n x y z) (k : Fin 3) : h.labels k ∈ piece C n x := by
  rw [h.orbit]
  fin_cases k <;> simp [labels]

theorem Triple.sum (h : Triple n x y z) (ha : a ∈ T n) {w : I} (hw : w ∈ piece C n x)
    {A : Type*} [AddCommMonoid A] (f : I → A) (zero : ∀ j, product a w j = 0 → f j = 0) :
    ∑ j, f j = f x + f y + f z := by
  rw [← sum_subset (subset_univ ({x,y,z} : Finset I)) (f := f) (by
    intro j _ hj
    apply zero
    by_contra ne
    have occ : (B).Occurs a w j := (Perron.occurs ..).mpr (by
      unfold product at ne
      unfold Perron.N
      exact_mod_cast ne)
    have hit : j ∈ piece C n x := trans (B) (closed_stage (B) n) hw ⟨a,ha,occ⟩
    rw [h.orbit] at hit
    exact hj (by simpa using hit))]
  simp [h.yx.symm,h.zx.symm,h.yz,add_assoc]

theorem Triple.row (h : Triple n x y z) (ha : a ∈ T n) (k : Fin 3) :
    ∑ j, (product a (h.labels k) (h.labels j) : ℂ) * δ (h.labels j) = δ a * δ (h.labels k) := by
  rw [Fin.sum_univ_three]
  change (product a (h.labels k) x : ℂ) * δ x + (product a (h.labels k) y : ℂ) * δ y +
    (product a (h.labels k) z : ℂ) * δ z = _
  rw [← h.sum ha (h.mem k) (fun j => (product a (h.labels k) j : ℂ) * δ j)
    (fun j e => by rw [e,Int.cast_zero,zero_mul])]
  simp only [product,Int.cast_natCast]
  exact (pivotalDimension_sum_simples ℂ p _).symm.trans (pivotalDimension_tensor ℂ p _ _)

include hs in
theorem Triple.conjugates (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2))
    : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, LinearIndependent ℂ (fun (k : Fin 3) j =>
      (![1,σ^2,(σ^2)^2] : Fin 3 → ℂ ≃ₐ[ℚ] ℂ) k (δ (h.labels j))) := by
  obtain ⟨σ,moved⟩ := moving_actor motion
  obtain ⟨b,hb,ne⟩ := moved n
  have mb : ((σ^2)^2) (δ b) ≠ δ b := by
    dsimp only
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs b) with e|e
    · rw [e]; exact ne
    rw [e,map_neg,Ne,neg_inj]
    exact ne
  let v (j : Fin 3) := δ (h.labels j)
  have nv (j : Fin 3) : v j ≠ 0 := simple_quantumDimension_ne_zero ℂ
    (X := (h.labels j).rep) (p.iso.app _)
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![1,σ^2,(σ^2)^2]
  have li : LinearIndependent ℂ (fun k j => τ k (v j)) :=
    three_conjugates v nv _ _ (h.row p hb) _ mb
  exact ⟨σ,li⟩

include hs in
theorem Triple.mixing_moves (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2))
    (ha : a ∈ T n) (mix : ∃ k j : Fin 3, k ≠ j ∧ product a (h.labels k) (h.labels j) ≠ 0) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, (σ^2) (δ a) ≠ δ a := by
  obtain ⟨σ,li⟩ := h.conjugates p hs motion
  let v (j : Fin 3) := δ (h.labels j)
  let τ : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![1,σ^2,(σ^2)^2]
  let E := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  refine ⟨σ,fun fix => ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℂ := fun k j => product a (h.labels k) (h.labels j)
  have scalar : M.mulVecLin = (δ a) • LinearMap.id := by
    apply E.ext
    intro k
    have fixed : τ k (δ a) = δ a := by
      fin_cases k
      · rfl
      · exact fix
      change ((σ^2)^2) (δ a) = δ a
      rw [pow_two (σ^2),AlgEquiv.mul_apply,fix,fix]
    simp only [E,coe_basisOfLinearIndependentOfCardEqFinrank]
    funext j
    change ∑ r, (product a (h.labels j) (h.labels r) : ℂ) * τ k (v r) = δ a * τ k (v j)
    simpa only [v,map_sum,map_mul,map_intCast,fixed] using congrArg (τ k) (h.row p ha j)
  obtain ⟨k,j,diff,nz⟩ := mix
  have e := congrFun (LinearMap.congr_fun scalar (Pi.single j 1)) k
  change (M.mulVec (Pi.single j 1)) k = δ a * (Pi.single j (1 : ℂ) : Fin 3 → ℂ) k at e
  rw [Matrix.mulVec_single_one,Pi.single_eq_of_ne diff,mul_zero] at e
  exact nz (Int.cast_eq_zero.mp (show (product a (h.labels k) (h.labels j) : ℂ) = 0 from e))

end PrimeOrbit
end CatLib.Frobenius.Tower
