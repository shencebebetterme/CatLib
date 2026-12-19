/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:02:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompressedFlag

/-! # Fusion crossings within a single unit-actor suborbit at split primes -/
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

variable {L : Finset J → Submodule (integralClosure ℤ ℂ ⧸ P) (SimpleClass C → (integralClosure ℤ ℂ ⧸ P))}
variable {γ : Type*} [Fintype γ]

theorem pivotal_unit_ratio (p : PivotalStructure C) (hs : p.IsSpherical)
    {i j : I} (hj : j ∈ piece C n x) (hi : i ∈ unitBlock n x j) :
    δ p i / δ p j ∈ dimField (unitActors n x) ∧ IsIntegral ℤ (δ p i / δ p j) ∧
      IsIntegral ℤ (δ p i / δ p j)⁻¹ := by
  obtain ⟨_,fwd,rev⟩ := inside hj hi
  have m := unit_ratio p hs hi
  have pos : d i / d j ∈ dimField (unitActors n x) ∧ IsIntegral ℤ (d i / d j) ∧
      IsIntegral ℤ (d i / d j)⁻¹ := ⟨m,fwd,by rwa [inv_div]⟩
  have neg : -(d i / d j) ∈ dimField (unitActors n x) ∧ IsIntegral ℤ (-(d i / d j)) ∧
      IsIntegral ℤ (-(d i / d j))⁻¹ :=
    ⟨IntermediateField.neg_mem _ m,fwd.neg,by rw [inv_neg,inv_div]; exact rev.neg⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with a | a <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs j) with b | b <;>
    rw [a,b]
  · exact pos
  · rw [div_neg]
    exact neg
  · rw [neg_div]
    exact neg
  · rw [neg_div,div_neg,neg_neg]
    exact pos

omit [Fintype J] [Fintype γ] in
theorem unit_grouping (p : PivotalStructure C) (hs : p.IsSpherical)
    {U : Set I} (fix : ∀ r, dimField (unitActors n x) ≤ fixedBy (ρ r))
    (rep : γ → I) (idx : I → γ) (mem : ∀ t, rep t ∈ piece C n x)
    (group : ∀ i ∈ U, i ∈ unitBlock n x (rep (idx i))) :
    ∃ g : Grouping p ρ U n x γ, g.index = idx ∧ ∀ i ∈ U, IsUnit (g.coeff i) := by
  let c (i : I) : Zbar := if hi : i ∈ U then
    ⟨_,(pivotal_unit_ratio p hs (mem _) (group i hi)).2.1⟩ else 0
  have val (i : I) (hi : i ∈ U) : (c i : ℂ) = δ p i / δ p (rep (idx i)) := by
    simp [c,hi]
  refine ⟨⟨rep,mem,idx,c,fun i hi => by simp [c,hi],?_⟩,rfl,?_⟩
  · intro i hi r
    have e : ρ r (δ p i / δ p (rep (idx i))) = δ p i / δ p (rep (idx i)) :=
      fix r (pivotal_unit_ratio p hs (mem _) (group i hi)).1
    rw [val i hi,← e,map_div₀,div_mul_cancel₀]
    exact (map_ne_zero_iff _ (ρ r).injective).mpr (simple_quantumDimension_ne_zero ℂ
      (X := (rep (idx i)).rep) (p.iso.app _))
  intro i hi
  have nz (a : I) : δ p a ≠ 0 :=
    simple_quantumDimension_ne_zero ℂ (X := a.rep) (p.iso.app _)
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,(pivotal_unit_ratio p hs (mem _) (group i hi)).2.2⟩,
    Subtype.ext ?_⟩
  change (c i : ℂ) * (δ p i / δ p (rep (idx i)))⁻¹ = 1
  rw [val i hi,mul_inv_cancel₀ (div_ne_zero (nz _) (nz _))]

/-- Every prime-to-l crossing must have a second prime-to-l output in
the same group. Other surviving groups cannot supply this cancellation. -/
theorem FusionFlag.unit_crossing (h : FusionFlag p V l y n x ρ L) (hs : p.IsSpherical)
    (pl : (l : Zbar) ∈ P) (pr : l.Prime)
    (fix : ∀ r, dimField (unitActors n x) ≤ fixedBy (ρ r))
    (rep : γ → I) (idx : I → γ) (mem : ∀ t, rep t ∈ piece C n x)
    (group : ∀ i ∈ retained V l y n x, i ∈ unitBlock n x (rep (idx i)))
    (tight : Fintype.card γ ≤ Fintype.card J)
    (ha : a ∈ T n) {i j : I} (out : i ∉ retained V l y n x)
    (hit : j ∈ retained V l y n x) (nz : ¬ (l : ℤ) ∣ PrimeOrbit.product a i j) :
    ∃ k ∈ retained V l y n x, k ≠ j ∧ k ∈ unitBlock n x j ∧
      ¬ (l : ℤ) ∣ PrimeOrbit.product a i k := by
  obtain ⟨g,eg,units⟩ := unit_grouping p hs fix rep idx mem group
  have ne : π (g.coeff j) ≠ 0 := ((units j hit).map (π)).ne_zero
  obtain ⟨k,hk,kj,eq,nk⟩ :=
    h.second_output g tight ha out (mul_ne_zero (nonzero_mod pl pr nz) ne)
  refine ⟨k,hk,kj,?_,?_⟩
  · rw [eg] at eq
    have ek := group k hk
    rw [eq] at ek
    exact trans (B) (closed_labels (unitStage n x))
      (back (B) (closed_labels (unitStage n x)) (group j hit)) ek
  rintro ⟨v,e⟩
  apply nk
  have z : (l : κ) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr pl)
  rw [e,Int.cast_mul,Int.cast_natCast,z,zero_mul,zero_mul]

end CatLib.Frobenius.Tower.OrbitDegree
