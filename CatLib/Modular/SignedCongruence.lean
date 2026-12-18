/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:04:03 +08:00
-/
module

public import CatLib.Modular.LinearCongruenceSymmetry
public import CatLib.NumberTheory.TwistPowerAverage
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # Exact Galois symmetry of a diagonal with a signed permutation action -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Matrix MulAut
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

theorem residue (σ : ℂ ≃+* ℂ) (N : ℕ) [NeZero N] :
    ∃ a : ℕ, a.Coprime N ∧ (∃ k : ℕ, a^2 = 1+12*k) ∧
      ∀ x : ℂ, x^N = 1 → σ x = x^a := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (12*N)
  obtain ⟨a,_,cop,e⟩ := hz.isPrimitiveRoot_iff.mp (hz.map_of_injective σ.injective)
  obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_right.mp cop
  refine ⟨a,cb,?_,?_⟩
  · have eq : (a : ZMod 12)^2 = 1 := by
      simpa [ZMod.coe_unitOfCoprime] using
        (show ∀ u : (ZMod 12)ˣ, (u : ZMod 12)^2 = 1 by decide) (ZMod.unitOfCoprime a ca)
    have em : a^2 % 12 = 1 := (ZMod.natCast_eq_natCast_iff _ 1 12).mp (by simpa using eq)
    exact ⟨a^2 / 12, by have := Nat.mod_add_div (a^2) 12; omega⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := hz.eq_pow_of_pow_eq_one (show x^(12*N) = 1 by
      rw [mul_comm,pow_mul,hx,one_pow])
    rw [map_pow,← e,← pow_mul,← pow_mul,mul_comm a]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem scalar_root : Rooted (ProjGenLinGroup.mk : GL I ℂ →* PGL(I,ℂ)) := by
  intro x hx
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at hx
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) (by decide : 0 < (3:ℕ))
  have nz : z ≠ 0 := fun h => u.ne_zero (by rw [← hz,h]; norm_num)
  exact ⟨GeneralLinearGroup.scalar I (Units.mk0 z nz),ProjGenLinGroup.mk_scalar _,
    by rw [← map_pow,show Units.mk0 z nz ^ 3 = u from Units.ext hz]⟩

theorem scalar_stable (σ : ℂ ≃+* ℂ) (x : GL I ℂ) (hx : ProjGenLinGroup.mk x = 1) :
    ProjGenLinGroup.mk (GeneralLinearGroup.map σ.toRingHom x) = 1 := by
  rw [ProjGenLinGroup.mk_eq_one,GeneralLinearGroup.center_eq_range_scalar] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [GeneralLinearGroup.map_scalar,ProjGenLinGroup.mk_scalar]

theorem signed (σ : ℂ ≃+* ℂ) (s : GL I ℂ) (π : Equiv.Perm I) (ε : I → ℂ)
    (sgn : ∀ i, ε i = 1 ∨ ε i = -1)
    (row : ∀ i j, σ (s.val i j) = ε i * s.val (π i) j)
    (col : ∀ i j, σ (s.val i j) = ε j * s.val i (π j)) :
    let τ := GeneralLinearGroup.map (n := I) σ.toRingHom
    ∃ g : GL I ℂ, τ s = g*s ∧ τ s = s*g⁻¹ ∧ τ g = g ∧
      ∀ i j, g.val i j = if π i = j then ε i else 0 := by
  let τ := GeneralLinearGroup.map (n := I) σ.toRingHom
  let g := τ s*s⁻¹
  have left : τ s = g*s := by simp [g]
  let M := Matrix.of fun i j => if π i = j then ε i else 0
  have entry : g.val = M := by
    apply s.isUnit.mul_right_cancel
    rw [← Units.val_mul,← left]
    ext i j
    change σ (s.val i j) = _
    simp [Matrix.mul_apply,M,row]
  refine ⟨g,left,?_,?_,fun i j => by rw [entry]; rfl⟩
  · rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    rw [Units.val_mul,entry]
    ext i j
    obtain ⟨k,rfl⟩ := π.surjective j
    have ee : ε k * ε k = 1 := by rcases sgn k with h|h <;> simp [h]
    simp only [Matrix.mul_apply,M,of_apply,EmbeddingLike.apply_eq_iff_eq,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq' _ k,ite_eq_left (Finset.mem_univ k)]
    change σ (s.val i k) * ε k = _
    rw [col,mul_comm _ (s.val _ _),mul_assoc,ee,mul_one]
  · apply Units.ext
    ext i j
    change σ (g.val i j) = _
    rw [entry]
    rcases sgn i with h|h <;> simp [M,h,apply_ite σ]

theorem signed_conjugation {g t : GL I ℂ} {d : I → ℂ} (ht : t.val = diagonal d)
    {π : Equiv.Perm I} {ε : I → ℂ}
    (entry : ∀ i j, g.val i j = if π i = j then ε i else 0) :
    (conj g t).val = diagonal (fun i => d (π i)) := by
  apply g.isUnit.mul_right_cancel
  rw [← Units.val_mul,conj_apply,inv_mul_cancel_right,Units.val_mul,ht]
  ext i j
  rw [mul_diagonal,diagonal_mul,entry]
  split
  · subst j; exact mul_comm _ _
  · simp

theorem signed_symmetry {N : ℕ} [NeZero N] {s t : GL I ℂ}
    (ρ : SL(2,ZMod N) →* PGL(I,ℂ))
    (hs : ρ (CongruenceProjection.inversion (ZMod N)) = ProjGenLinGroup.mk s)
    (ht : ρ (CongruenceProjection.upper 1) = ProjGenLinGroup.mk t)
    (s4 : s^4 = 1) (st : (s*t)^3 = s^2)
    (σ : ℂ ≃+* ℂ) (π : Equiv.Perm I) (ε : I → ℂ) (sgn : ∀ i, ε i = 1 ∨ ε i = -1)
    (row : ∀ i j, σ (s.val i j) = ε i * s.val (π i) j)
    (col : ∀ i j, σ (s.val i j) = ε j * s.val i (π j))
    (d : I → ℂ) (dt : t.val = diagonal d) (nz : ∀ i, d i ≠ 0)
    (M : ℕ) [NeZero M] (period : ∀ i, d i ^ M = 1)
    (ratios : ∀ i j, σ (σ (d i / d j)) = d (π i) / d (π j)) (i : I) :
    σ (σ (d i)) = d (π i) := by
  obtain ⟨a,cop,ha,act⟩ := residue σ (N*M)
  let τ := GeneralLinearGroup.map (n := I) σ.toRingHom
  have power : τ t = t^a := by
    apply Units.ext
    change t.val.map σ = _
    rw [dt,diagonal_map (map_zero σ),Units.val_pow_eq_pow_val,dt,diagonal_pow]
    congr 1
    funext j
    exact act _ (by rw [mul_comm,pow_mul,period,one_pow])
  obtain ⟨g,left,right,fixed,entry⟩ := signed σ s π ε sgn row col
  have eq := signed_conjugation dt entry
  have val : (τ (τ t)).val = diagonal (fun j => σ (σ (d j))) := by
    change (t.val.map σ).map σ = _
    rw [dt,diagonal_map (map_zero σ),diagonal_map (map_zero σ)]
  have proj : ProjGenLinGroup.mk (conj g t) = ProjGenLinGroup.mk (τ (τ t)) := by
    let z := d (π i) / σ (σ (d i))
    have sn (j : I) := (map_ne_zero σ).mpr ((map_ne_zero σ).mpr (nz j))
    symm
    apply ProjGenLinGroup.mk_eq_mk_iff.mpr
    refine ⟨Units.mk0 z (div_ne_zero (nz _) (sn _)),Units.ext ?_⟩
    rw [Units.val_mul,eq,val,GeneralLinearGroup.coe_scalar,scalar_apply,diagonal_mul_diagonal]
    congr 1
    funext j
    change σ (σ (d j)) * (d (π i) / σ (σ (d i))) = _
    have h := ratios j i
    rw [map_div₀,map_div₀,div_eq_div_iff (sn i) (nz _)] at h
    rw [← mul_div_assoc,h,mul_div_cancel_right₀ _ (sn i)]
  rw [power,map_pow,power,← pow_mul,←sq] at proj
  let u := ZMod.unitOfCoprime a (Nat.coprime_mul_iff_right.mp cop).1
  have key := linear_symmetry ProjGenLinGroup.mk ProjGenLinGroup.mk_surjective
    (fun _ => ProjGenLinGroup.mk_eq_one.mp) scalar_root ρ s4 st hs ht τ (scalar_stable σ)
    left right fixed power ha u rfl proj
  rw [key,val] at eq
  simpa only [diagonal_apply_eq] using congrArg (fun m => m i i) eq

end CatLib.CubicMultiplier
