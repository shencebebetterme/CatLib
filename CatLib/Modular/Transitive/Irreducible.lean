/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:13:23 +08:00
-/
module

public import CatLib.Modular.Transitive.Fibers
public import CatLib.Modular.Transitive.Separation

/-! # Minimality and irreducibility for transitive modular categories -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
namespace Action
variable (h : Action r)
include h

theorem system [NeZero (ribbonTwistLevel r)] (ρ : SL(2,ZMod (ribbonTwistLevel r)) →* PGL(SimpleClass C,ℂ))
    (hs : ρ (CongruenceProjection.inversion (ZMod N)) = ρ₀ (ribbonHopfGL r h.modular))
    (ht : ρ (CongruenceProjection.upper 1) = ρ₀ (ribbonTranslationGL r)) :
    TranslationSpectrum.System ρ (ribbonHopfGL r h.modular) (ribbonTranslationGL r)
      (fun j => (t j)⁻¹) := by
  let T := ribbonTranslationGL r
  let f (j : L) := (t j)⁻¹
  have val : T.val = Matrix.diagonal f := rfl
  have data : TranslationSpectrum.System ρ (ribbonHopfGL r h.modular) T f := by
    refine ⟨hs,ht,h.level_coprime.symm.of_dvd_left (by decide : 2 ∣ 6),val,?_,?_,
      fun _ _ hp hm => h.short_spectrum hp hm,?_,fun v X e => h.vacuum_fixed ρ hs ht e⟩
    · apply Units.ext
      rw [Units.val_pow_eq_pow_val,val,diagonal_pow,Units.val_one,← Matrix.diagonal_one]
      congr 1
      funext j
      change ((t j)⁻¹)^N = 1
      rw [inv_pow,(ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _),inv_one]
    · let x : L → ℂ := Pi.single u 1
      refine ⟨x,fun e => by simpa [x] using congrFun e u,?_⟩
      funext j
      change (T.val *ᵥ x) j = _
      rw [val,Matrix.mulVec_diagonal]
      by_cases e : j = u
      · rw [e,show f u = 1 by unfold f;rw [twistScalar_vacuum_over,inv_one],one_mul]
      simp [x,e]
    · intro j k e
      obtain ⟨v,X,a,hsq,hx,ne,ev⟩ := h.fiber_move ρ hs ht j k (inv_injective e)
      exact ⟨X,a,⟨v,hsq,hx⟩,ne,ev⟩
  exact data

theorem vacuum_twist {i : L} (hi : t i = 1) : i = u := by
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  obtain ⟨ρ,hs,ht⟩ := exists_ribbon_projective_congruence r h.modular
  let T := ribbonTranslationGL r
  let f (j : L) := (t j)⁻¹
  have val : T.val = Matrix.diagonal f := rfl
  have data := h.system ρ hs ht
  exact data.vacuum h.level_squarefree (show f i = 1 by simp [f,hi])
    (show f u = 1 by simp [f,twistScalar_vacuum_over])

/-- Every twist occurs with multiplicity one. -/
theorem twist_injective : Function.Injective t := by
  intro i j eq
  obtain ⟨σ,ev⟩ := h.move i
  obtain ⟨π,move,rat⟩ := ribbon_galois_twist_ratios r h.modular σ.toRingEquiv
  have e : π u = i := by
    apply column_fixed_label r h.modular
    intro k
    rw [← move,ribbonDimension_vacuum,div_one,sMatrix_vacuum_over]
    exact ev k
  obtain ⟨k,rfl⟩ := π.surjective j
  have a := rat k (fusionUnitClass ℂ)
  rw [twistScalar_vacuum_over,div_one,e,eq,div_self (show t (π k) ≠ 0 from (Vafa.twistUnit ℂ r _).ne_zero)] at a
  have b : t k = 1 := σ.injective (σ.injective (by rw [map_one,map_one];exact a))
  rw [h.vacuum_twist b,e]

/-- Normalized twists are exactly one free orbit of the group of squares.
Using complex automorphisms avoids choosing a cyclotomic conductor. -/
theorem minimal {c : ℂ} (root : c^3 = multiplicativeCentralCharge r) :
    Function.Injective (fun i : L => t i / c) ∧
      Set.range (fun i : L => t i / c) =
        Set.range (fun σ : ℂ ≃ₐ[ℚ] ℂ => σ (σ c⁻¹)) := by
  have cn := (IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r h.modular)
    (by decide : (3:ℕ) ≠ 0)).isUnit.ne_zero
  refine ⟨fun i j e => h.twist_injective ((div_left_inj' cn).mp e),?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨σ,e⟩ := h.shift root i
    refine ⟨σ,?_⟩
    dsimp only
    rw [map_inv₀,map_inv₀,inv_eq_one_div,div_eq_div_iff
      ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr cn)) cn,one_mul,mul_comm,e]
  · rintro ⟨σ,rfl⟩
    obtain ⟨π,_,tw⟩ := squaredGaloisSymmetry r h.modular root σ
    have a := tw (fusionUnitClass ℂ)
    dsimp only at a
    rw [twistScalar_vacuum_over,one_div] at a
    exact ⟨π u,a.symm⟩

/-- Ng–Wang–Zhang, Theorem 5.14. No nontrivial subspace is stable
under both generators, for any nonzero normalizing scalars. -/
theorem irreducible (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (U : Submodule ℂ (L → ℂ))
    (hs : ∀ x ∈ U, a • (S *ᵥ x) ∈ U)
    (ht : ∀ x ∈ U, b • (Matrix.diagonal t *ᵥ x) ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  have nz (i j : L) : S i j ≠ 0 := by
    obtain ⟨σ,e,_⟩ := h.row i
    rw [e]
    exact mul_ne_zero ((map_ne_zero σ).mpr (ribbonSimpleDimension_ne_zero _ _))
      (ribbonSimpleDimension_ne_zero _ _)
  apply TranslationSpectrum.irreducible h.twist_injective S nz U
  · intro x hx
    have e := U.smul_mem b⁻¹ (ht x hx)
    rw [inv_smul_smul₀ hb] at e
    exact (funext (Matrix.mulVec_diagonal t x) : Matrix.diagonal t *ᵥ x = fun i => t i * x i) ▸ e
  · intro x hx
    simpa only [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ (hs x hx)

end Action

end CatLib.Transitive
