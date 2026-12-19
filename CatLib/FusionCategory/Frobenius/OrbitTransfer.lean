/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:08:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrdinaryReduction
public import CatLib.FusionCategory.Frobenius.RelationFlag

/-! # Transporting exact dimension relations along right tensor products -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

attribute [local instance] Ideal.Quotient.field
variable {J : Type*} [Fintype J] {ρ : J → (ℂ ≃ₐ[ℚ] ℂ)} [P.IsMaximal]
local notation "κ" => ((Zbar) ⧸ P)
local notation "π" => Ideal.Quotient.mk P
variable {p : PivotalStructure C}
local notation "δ" p:arg i:arg => pivotalDimension ℂ p (SimpleClass.rep i)

local notation "N" => PrimeOrbit.product
local notation "U" n:arg => univ.filter (· ∈ T n)


theorem pivotal_entry (p : PivotalStructure C) (hs : p.IsSpherical) {i j : I}
    (hj : j ∈ piece C n i) :
    (∑ a ∈ U n, (N a i j : ℂ) * δ p a) * weight C n i =
      mass d (T n) * δ p i * δ p j := by
  let S := ClosedSimpleClasses.generated ℂ (T n)
  have eq : T n = S.mem := Set.Subset.antisymm
    (fun _ hi => BasedRingData.Generated.of_mem hi)
    ((B).generated_subset (closed_stage (B) n) (Set.Subset.refl _))
  have mem : j ∈ orbit (B) S.mem i := by rw [← eq]; exact hj
  obtain ⟨c,hc⟩ := OrbitProjector.proportional p S i
  have e : OrbitProjector.entry p S i j * δ p i = OrbitProjector.entry p S i i * δ p j := by
    rw [hc j mem,hc i (self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels S) i)]
    exact mul_right_comm ..
  have ne : δ p i ≠ 0 := simple_quantumDimension_ne_zero ℂ (X := i.rep) (p.iso.app i.rep)
  have diag := OrbitProjector.partial_mass p S i
  simp_rw [pivotal_square p hs] at diag
  have E : univ.filter S.mem = U n := by
    ext a
    rw [mem_filter,mem_filter,eq]
    rfl
  rw [E,← eq] at diag
  change OrbitProjector.entry p S i i * weight C n i = mass d (T n) * d i ^ 2 at diag
  rw [← pivotal_square p hs i] at diag
  have ent : ∑ a ∈ U n, (N a i j : ℂ) * δ p a = OrbitProjector.entry p S i j := by
    simp only [PrimeOrbit.product,Int.cast_natCast,OrbitProjector.entry,E]
  rw [ent]
  apply mul_right_cancel₀ ne
  rw [mul_right_comm,e,mul_right_comm (OrbitProjector.entry p S i i),diag,sq]
  ring

/-- An arbitrary eigenvector for the pivotal character is proportional
to the pivotal dimension vector on each orbit separately. -/
theorem pivotal_line (p : PivotalStructure C) (hs : p.IsSpherical)
    (w : I → ℂ) (eig : ∀ a ∈ T n, ∀ i, ∑ j, (N a i j : ℂ) * w j = δ p a * w i)
    (x : I) :
    ∃ c : ℂ, ∀ i ∈ piece C n x, w i = c * δ p i := by
  refine ⟨(∑ j ∈ O n x, δ p j * w j) / weight C n x,fun i hi => ?_⟩
  have e : (∑ j ∈ O n i, (∑ a ∈ U n, (N a i j : ℂ) * δ p a) * w j) =
      mass d (T n) * w i := by
    rw [sum_subset (s₁ := O n i) (s₂ := univ) (subset_univ _) (f :=
      fun j => (∑ a ∈ U n, (N a i j : ℂ) * δ p a) * w j)]
    · simp only [sum_mul,mass]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      simp_rw [mul_right_comm _ (δ p a)]
      rw [← sum_mul,eig a (mem_filter.mp ha).2]
      rw [pivotal_square p hs a |>.symm]
      ring
    intro j _ out
    suffices z : (∑ a ∈ U n, (N a i j : ℂ) * δ p a) = 0 by rw [z,zero_mul]
    apply sum_eq_zero
    intro a ha
    have z : N a i j = 0 := by
      by_contra nz
      exact out (mem_filter.mpr ⟨mem_univ _,a,(mem_filter.mp ha).2,
        (Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr (Int.natCast_ne_zero.mp nz))⟩)
    rw [z,Int.cast_zero,zero_mul]
  have r : piece C n i = piece C n x := (piece_eq_iff ..).mpr hi
  have we : weight C n i = weight C n x := by rw [weight,weight,r]
  rw [div_mul_eq_mul_div,eq_div_iff (mass_ne n x)]
  apply mul_left_cancel₀ (mass_stage_ne_zero (C := C) n)
  rw [← mul_assoc,← e,← r,← we,sum_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mul_right_comm,pivotal_entry p hs (mem_filter.mp hj).2]
  ring


private theorem ordinary_assoc (a i z j : I) :
    ∑ t, (N a i t : ℂ) * (N t z j : ℂ) = ∑ t, (N i z t : ℂ) * (N a t j : ℂ) := by
  have h := congrArg (fun R : Matrix I I ℕ => R j z) (fusionMatrix_mul_eq_sum ℂ a.rep i.rep)
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply] at h
  simp only [nsmul_eq_mul] at h
  have eq : ∑ t : I, fusionMultiplicity ℂ a.rep i.rep t.rep * fusionMultiplicity ℂ t.rep z.rep j.rep =
      ∑ t : I, fusionMultiplicity ℂ i.rep z.rep t.rep * fusionMultiplicity ℂ a.rep t.rep j.rep :=
    h.symm.trans (sum_congr rfl fun _ _ => Nat.mul_comm _ _)
  simp only [PrimeOrbit.product,Int.cast_natCast]
  exact_mod_cast eq

/-- Right multiplication by any simple, restricted to a single source
orbit. Evaluation at the target will ignore all other outputs. -/
def rightBlock (n : ℕ) (x z i j : I) : ℤ :=
  if i ∈ piece C n x then N i z j else 0

omit [Fintype J] in
theorem right_block_line (p : PivotalStructure C) (hs : p.IsSpherical)
    (n : ℕ) (x y z : I) (ρ : J → A) :
    ∃ c : ℂ, ∀ r i, ∑ j, (rightBlock n x z i j : ℂ) * ordinaryVectors p n y ρ r j =
      ρ r c * ordinaryVectors p n x ρ r i := by
  let e : Unit → A := fun _ => AlgEquiv.refl
  let v := ordinaryVectors p n y e ()
  let w := fun i => ∑ j, (N i z j : ℂ) * v j
  have eig (a : I) (ha : a ∈ T n) (i : I) :
      ∑ t, (N a i t : ℂ) * w t = δ p a * w i := by
    simp only [w,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,ordinary_assoc,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp_rw [mul_assoc]
    rw [← mul_sum,show ∑ j, (N a t j : ℂ) * v j = δ p a * v t from ordinary_eigen p ha y e () t]
    ring
  obtain ⟨c,hc⟩ := pivotal_line p hs w eig x
  refine ⟨c,fun r i => ?_⟩
  by_cases hi : i ∈ piece C n x
  · have eq (j : I) : ρ r (v j) = ordinaryVectors p n y ρ r j := by
      by_cases h : j ∈ piece C n y <;> simp [v,ordinaryVectors,h,e]
    have val : ordinaryVectors p n x ρ r i = ρ r (δ p i) := by simp [ordinaryVectors,hi]
    simpa only [w,map_sum,map_mul,map_intCast,eq,rightBlock,hi,ite_true,val] using
      congrArg (ρ r) (hc i hi)
  simp [ordinaryVectors,rightBlock,hi]

omit [Fintype J] [P.IsMaximal] in
/-- Transfer the integral lift of a relation before reduction. This
does not divide by any intertwining scalar in the residue field. -/
theorem layer_right (p : PivotalStructure C) (hs : p.IsSpherical)
    {S : Finset J} {v : I → κ}
    (hv : v ∈ relationLayer P (ordinaryVectors p n x ρ) S) (y z : I) :
    actRow (rightBlock n x z) v ∈ relationLayer P (ordinaryVectors p n y ρ) S := by
  obtain ⟨u,rel,red⟩ := layer_iff.mp hv
  obtain ⟨c,line⟩ := right_block_line p hs n x y z ρ
  refine layer_iff.mpr ⟨actRow (rightBlock n x z) u,?_,?_⟩
  · intro r hr
    have val (j : I) : ((actRow (rightBlock n x z) u j : Zbar) : ℂ) =
        ∑ i, (u i : ℂ) * (rightBlock n x z i j : ℂ) := by
      change (Zbar).val (actRow _ _ _) = _
      simp only [actRow,map_sum,map_mul,map_intCast]
      rfl
    simp only [val,sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc,← mul_sum,line,mul_left_comm _ (ρ r c)]
    rw [← mul_sum,rel r hr,mul_zero]
  intro j
  simp only [actRow,map_sum,map_mul,map_intCast,red]

end CatLib.Frobenius.Tower.OrbitDegree
