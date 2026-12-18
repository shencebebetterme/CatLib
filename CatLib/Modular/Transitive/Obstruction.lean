/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:56:01 +08:00
-/
module

public import CatLib.Modular.Transitive.Congruence
public import CatLib.Modular.Transitive.Lift

/-! # A small prime-order spectrum excludes a square factor of the projective level -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open Matrix Module
open scoped MatrixGroups Classical
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "V" => I → ℂ
local notation "π" => ProjGenLinGroup.mk
local notation "sc" => GeneralLinearGroup.scalar I

set_option maxHeartbeats 800000

theorem step (T X : GL I ℂ) :
    X*T⁻¹ = T⁻¹*((T*X*T⁻¹*X⁻¹)*X) := by group

theorem obstruction [Nonempty I] {p : ℕ} (hp : p.Prime)
    {s : Finset ℂ} (small : 2*s.card < p) (T S : GL I ℂ) (m : ℕ)
    {f : I → ℂ} (hd : (T^m).val = diagonal f)
    (vals : ∀ i, f i ∈ s ∧ f i ^ p = 1)
    {R : Type*} [CommRing R] (h : (m:R)^2 = 0)
    (ρ : SL(2,R) →* PGL(I,ℂ)) (hs : ρ (CongruenceProjection.inversion R) = π S)
    (ht : ρ (CongruenceProjection.upper 1) = π T) : π T ^ (m*2) = 1 := by
  let A := T^m
  let B := S*A*S⁻¹
  let C := T*B*T⁻¹*B⁻¹
  let M := T*C*T⁻¹*C⁻¹
  have ha : ρ (CongruenceProjection.upper (m:R)) = π A := by
    rw [show CongruenceProjection.upper (m:R) = CongruenceProjection.upper (1:R)^m by
      rw [CongruenceProjection.upper_pow,one_mul],map_pow,ht,← map_pow]
  obtain ⟨ab,ca,cb,mm⟩ := layer _ h
  have r := And.intro (ab.map ρ) (And.intro (ca.map ρ) (And.intro (cb.map ρ) (congrArg ρ mm)))
  simp only [map_mul,map_inv,map_pow,hs,ht,ha] at r
  have proj : Commute (π A) (π B) ∧ Commute (π C) (π A) ∧ Commute (π C) (π B) ∧
      π M = π (A^2) := by
    unfold M C B
    simpa only [map_mul,map_inv,map_pow] using r
  have sa : Short p s A := Short.diag hd vals
  have sb : Short p s B := sa.conj S
  have ab' : Commute A B := sa.commute hp small B proj.1
  have ac' : Commute A C := sa.commute hp small C proj.2.1.symm
  have bc' : Commute B C := sb.commute hp small C proj.2.2.1.symm
  obtain ⟨a,ma⟩ := lifts proj.2.2.2
  have com {X : GL I ℂ} (ax : Commute A X) : Commute M X := by
    rw [ma]
    exact Commute.mul_left (Subgroup.mem_center_iff.mp
      (ProjGenLinGroup.mk_eq_one.mp (ProjGenLinGroup.mk_scalar a)) X |>.symm) (ax.pow_left 2)
  have mt : Commute M T⁻¹ := com ((Commute.refl T).pow_left m).inv_right
  have all (i : I) : (a:ℂ) * f i ^ 2 = 1 := by
    let v : V := Pi.single i (1:ℂ)
    have e : act A v = f i • v := by
      change (T^m).val *ᵥ v = _
      rw [hd]
      ext j
      rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
      by_cases eq : j = i
      · rw [eq]
      · simp [v,eq]
    apply curve hp s small (act B) (act C) (act M) (act T⁻¹) (faithful _)
      ((com ac').map act) ((com ab').map act) (bc'.symm.map act)
      (by simpa only [C,M,map_mul] using congrArg act (step T B))
      (by simpa only [C,M,map_mul] using congrArg act (step T C))
      (mt.map act).eq sb (show v ≠ 0 from fun he => by simpa [v] using congrFun he i)
    rw [ma,map_mul,End.mul_apply,scalar_action,sq,map_mul,End.mul_apply,e,map_smul,e,
      smul_smul,smul_smul,sq,mul_assoc]
  have one : M = 1 := by
    apply Units.ext
    rw [ma,Units.val_mul,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,Units.val_pow_eq_pow_val]
    change diagonal _ * (T^m).val ^ 2 = (1 : Matrix I I ℂ)
    rw [hd,diagonal_pow,diagonal_mul_diagonal]
    exact (congrArg diagonal (funext all)).trans diagonal_one
  rw [pow_mul,← map_pow,← map_pow,← proj.2.2.2,one,map_one]

end CatLib.TranslationSpectrum
