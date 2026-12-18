/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:06:03 +08:00
-/
module

public import CatLib.Modular.SignedCongruence
public import CatLib.Modular.ColumnCharge
public import CatLib.FusionCategory.Center.ProjectiveCongruence

/-! # Linear Galois symmetry of any complex modular category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open Matrix CategoryTheory
open scoped Classical
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "L" => SimpleClass C
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "δ" => (‖ribbonGaussSum r‖ : ℂ)
local notation "t" => twistScalar ℂ r
local notation "ξ" => multiplicativeCentralCharge r
local notation "N" => ribbonTwistLevel r

include hm
set_option backward.isDefEq.respectTransparency false

private theorem signed_rows (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (S i j / d i) = S (π i) j / d (π i))
    (sqD : δ ^ 2 = D) (nz : δ ≠ 0) :
    ∃ ε : L → ℂ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, σ (δ⁻¹ * S i j) = ε i * (δ⁻¹ * S (π i) j) := by
  let f (i : L) := d i / δ
  have dn (i : L) : f i ≠ 0 := div_ne_zero (ribbonSimpleDimension_ne_zero r i) nz
  refine ⟨fun i => σ (f i) / f (π i),fun i => ?_,fun i j => ?_⟩
  · apply sq_eq_one_iff.mp
    rw [div_pow,← map_pow]
    have e : σ (f i ^ 2) = f (π i)^2 := by
      simp only [f,div_pow,sqD]
      exact galois_normalized_weight r hm σ π move i
    rw [e,div_self (pow_ne_zero _ (dn _))]
  · have h (a : L) : δ⁻¹ * S a j = f a * (S a j / d a) := by
      unfold f
      have hn := ribbonSimpleDimension_ne_zero r a
      field_simp
    rw [h,h,map_mul,move,← mul_assoc,div_mul_cancel₀ _ (dn _)]

/-- Dong–Lin–Ng, Theorem II(iii), equation (4.7). The same permutation acts on the characters
and on the normalized twists for every choice of cube root of the charge. -/
theorem ribbon_galois_normalized_twists {γ : ℂ} (root : γ^3 = ξ)
    (σ : ℂ ≃+* ℂ) (π : Equiv.Perm L)
    (move : ∀ i j, σ (S i j / d i) = S (π i) j / d (π i)) (i : L) :
    σ (σ (t i / γ)) = t (π i) / γ := by
  have sqD : δ ^ 2 = D := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      gaussSum_mul_conj r hm]
  have nz : δ ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm))
  have gn : γ ≠ 0 := by
    intro e
    have h := multiplicativeCentralCharge_norm r hm
    rw [← root,e] at h
    norm_num at h
  have fin : IsOfFinOrder γ := IsOfFinOrder.of_pow (root.symm ▸ centralCharge_torsion r hm)
    (by decide : (3 : ℕ) ≠ 0)
  let : NeZero (orderOf γ) := ⟨fin.orderOf_pos.ne'⟩
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  let s := GeneralLinearGroup.scalar L (Units.mk0 δ⁻¹ (inv_ne_zero nz)) * ribbonHopfGL r hm
  let b := GeneralLinearGroup.scalar L (Units.mk0 γ gn) * ribbonTranslationGL r
  have sv : s.val = δ⁻¹ • S := by rw [smul_eq_diagonal_mul]; rfl
  have bv : b.val = γ • diagonal (fun i => (t i)⁻¹) := by rw [smul_eq_diagonal_mul]; rfl
  obtain ⟨four,cube⟩ := normalized_modular_relations ℂ r hm sqD
  have s4 : s^4 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,sv]
    exact four
  have st : (s*b)^3 = s^2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_mul,Units.val_pow_eq_pow_val,sv,bv,
      mul_smul_comm,smul_pow,root,cube,smul_smul]
    change (ξ * ξ⁻¹) • _ = _
    rw [← root,mul_inv_cancel₀ (pow_ne_zero _ gn),one_smul]
  obtain ⟨ρ,hs,ht⟩ := exists_ribbon_projective_congruence r hm
  have hs' : ρ (CongruenceProjection.inversion (ZMod N)) = ProjGenLinGroup.mk s := by
    rw [hs]; simp only [s,map_mul,ProjGenLinGroup.mk_scalar,one_mul]
  have ht' : ρ (CongruenceProjection.upper 1) = ProjGenLinGroup.mk b := by
    rw [ht]; simp only [b,map_mul,ProjGenLinGroup.mk_scalar,one_mul]
  obtain ⟨ε,sign,row⟩ := signed_rows r hm σ π move sqD nz
  have row' (j k : L) : σ (s.val j k) = ε j * s.val (π j) k := by
    rw [sv]; exact row _ _
  have col (j k : L) : σ (s.val j k) = ε k * s.val j (π k) := by
    rw [sv,Matrix.smul_apply,Matrix.smul_apply,sMatrix_swap r j k,sMatrix_swap r j (π k)]
    exact row _ _
  let f (j : L) := γ / t j
  have dt : b.val = diagonal f := by
    rw [bv,← diagonal_smul]; rfl
  have tn (j : L) : t j ≠ 0 := (Vafa.twistUnit ℂ r j).ne_zero
  have fnz (j : L) : f j ≠ 0 := div_ne_zero gn (tn _)
  have period (j : L) : f j ^ (N * orderOf γ) = 1 := by
    have h := (ribbonTwistLevel_dvd_iff r _).mp (dvd_refl _) j
    rw [show f j = γ / t j from rfl,div_pow,pow_mul (t j),h,one_pow,
      Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow,div_one]
  have ratios (j k : L) : σ (σ (f j / f k)) = f (π j) / f (π k) := by
    obtain ⟨π',mov,rat⟩ := ribbon_galois_twist_ratios r hm σ
    have e (a : L) : π a = π' a := column_fixed_label r hm
      (fun x => (move a x).symm.trans (mov a x))
    have eq (a b : L) : f a / f b = t b / t a := by
      unfold f
      have := tn a
      have := tn b
      field_simp
    rw [eq,eq,e,e,rat]
  have h := CubicMultiplier.signed_symmetry ρ hs' ht' s4 st σ π ε sign row' col f dt
    fnz (N * orderOf γ) period ratios i
  simpa only [f,← map_inv₀,inv_div] using congrArg Inv.inv h

theorem squaredGaloisSymmetry {γ : ℂ} (root : γ^3 = ξ) :
    HasSquaredGaloisSymmetry r (fun i => t i / γ) := by
  intro σ
  obtain ⟨π,move,_⟩ := ribbon_galois_twist_ratios r hm σ.toRingEquiv
  exact ⟨π,move,ribbon_galois_normalized_twists r hm root σ.toRingEquiv π move⟩

theorem normalized_twist_order_dvd {γ : ℂ} (root : γ^3 = ξ) (i : L) :
    orderOf (t i / γ) ∣ carmichaelBound (2 * columnExponent r i) :=
  normalized_twist_bound r hm root (squaredGaloisSymmetry r hm root) i

theorem centralCharge_order_dvd :
    orderOf ξ ∣ carmichaelBound (2 * columnExponent r (fusionUnitClass ℂ)) / 3 := by
  obtain ⟨γ,root⟩ := IsAlgClosed.exists_pow_nat_eq ξ (by decide : 0 < (3:ℕ))
  exact centralCharge_bound_of_linear r hm root (squaredGaloisSymmetry r hm root)

end CatLib.FusionCenter
