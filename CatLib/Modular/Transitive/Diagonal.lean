/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:59:26 +08:00
-/
module

public import CatLib.Modular.Transitive.Squarefree

/-! # Realizing Galois permutations by diagonal matrices in the congruence quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix MulAut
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
local notation "δ" => (‖ribbonGaussSum r‖ : ℂ)
local notation "ρ₀" => ProjGenLinGroup.mk
namespace Action
variable (h : Action r)
include h

theorem galois_diagonal (ρ : SL(2,ZMod N) →* PGL(L,ℂ))
    (hs : ρ (CongruenceProjection.inversion (ZMod N)) = ρ₀ (ribbonHopfGL r h.modular))
    (ht : ρ (CongruenceProjection.upper 1) = ρ₀ (ribbonTranslationGL r))
    (σ : ℂ ≃ₐ[ℚ] ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (S i j / d i) = S (π i) j / d (π i))
    {a : ℕ} (v : (ZMod N)ˣ) (hv : (a:ZMod N) = (v:ZMod N))
    (power : ∀ z : ℂ, z^N = 1 → σ z = z^a) :
    ∃ (G : GL L ℂ) (ε : L → ℂ), ρ (CongruenceProjection.diagonal v) = ρ₀ G ∧
      (∀ i, ε i ≠ 0) ∧ ∀ (x : L → ℂ) i, TranslationSpectrum.act G x i = ε i * x (π i) := by
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  have sqD : δ ^ 2 = D := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r h.modular]
  have nz : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussSum_ne_zero r h.modular))
  let s := GeneralLinearGroup.scalar L (Units.mk0 δ⁻¹ (inv_ne_zero nz)) * ribbonHopfGL r h.modular
  let T := ribbonTranslationGL r
  have sv : s.val = δ⁻¹ • S := by rw [smul_eq_diagonal_mul]; rfl
  have hs' : ρ (CongruenceProjection.inversion (ZMod N)) = ρ₀ s := by
    rw [hs]; simp only [s,map_mul,ProjGenLinGroup.mk_scalar,one_mul]
  obtain ⟨ε,sign,row⟩ := signed_rows r h.modular σ.toRingEquiv π move sqD nz
  have row' (j k : L) : σ (s.val j k) = ε j * s.val (π j) k := by
    rw [sv]; exact row _ _
  have col (j k : L) : σ (s.val j k) = ε k * s.val j (π k) := by
    rw [sv,Matrix.smul_apply,Matrix.smul_apply,sMatrix_swap r j k,sMatrix_swap r j (π k)]
    exact row _ _
  let τ := GeneralLinearGroup.map (n := L) σ.toRingEquiv.toRingHom
  obtain ⟨g,left,right,_,entry⟩ := CubicMultiplier.signed σ.toRingEquiv s π ε sign row' col
  refine ⟨g,ε,?_,fun i => by rcases sign i with e|e <;> simp [e],fun x i => ?_⟩
  · have val : T.val = diagonal (fun j => (t j)⁻¹) := rfl
    have p : τ T = T^a := by
      apply Units.ext
      change T.val.map σ.toRingEquiv = _
      rw [val,diagonal_map (map_zero _),Units.val_pow_eq_pow_val,val,diagonal_pow]
      congr 1
      funext j
      exact power _ (by rw [inv_pow,(ribbonTwistLevel_dvd_iff r N).mp (dvd_refl _),inv_one])
    apply CubicMultiplier.projective_diagonal ρ₀ ProjGenLinGroup.mk_surjective ρ hs' ht τ
      (CubicMultiplier.scalar_stable _) left right p v hv
    obtain ⟨c,root⟩ := IsAlgClosed.exists_pow_nat_eq (multiplicativeCentralCharge r)
      (by decide : 0 < (3:ℕ))
    have cn := (IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r h.modular)
      (by decide : (3:ℕ) ≠ 0)).isUnit.ne_zero
    have eq : (MulAut.conj g T).val = diagonal (fun j => (t (π j))⁻¹) :=
      CubicMultiplier.signed_conjugation val entry
    have act : (τ (τ T)).val = diagonal (fun j => σ (σ (t j)⁻¹)) := by
      change (T.val.map σ.toRingEquiv).map σ.toRingEquiv = _
      rw [val,diagonal_map (map_zero _),diagonal_map (map_zero _)]; rfl
    rw [sq,pow_mul,← p,← map_pow,← p]
    symm
    apply ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨Units.mk0 (σ (σ c)/c) (div_ne_zero
      ((map_ne_zero σ).mpr ((map_ne_zero σ).mpr cn)) cn),Units.ext ?_⟩
    rw [Units.val_mul,eq,act,GeneralLinearGroup.coe_scalar,scalar_apply,diagonal_mul_diagonal]
    congr 1
    funext j
    have tw := congrArg Inv.inv
      (ribbon_galois_normalized_twists r h.modular root σ.toRingEquiv π move j)
    change (σ (σ (t j / c)))⁻¹ = (t (π j) / c)⁻¹ at tw
    rw [← map_inv₀,← map_inv₀,inv_div,inv_div,map_div₀,map_div₀] at tw
    change σ (σ (t j)⁻¹) * (σ (σ c) / c) = _
    rw [map_inv₀,map_inv₀,← mul_div_assoc,mul_comm _ (σ (σ c)),← div_eq_mul_inv,tw,
      div_right_comm,div_self cn,one_div]
  · change (g.val *ᵥ x) i = _
    simp [Matrix.mulVec,dotProduct,entry]

end Action

end CatLib.Transitive
