/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:28 +08:00
-/
module

public import CatLib.Modular.QuadraticMoment
public import CatLib.NumberTheory.CongruenceProjection.Quadratic

/-! # Paired quadratic modular rows

The joint estimate applies to any vector in an upper-fixed quadratic space,
including sums and differences of integral row contrasts.  The second
coefficient can be read directly from a twist moment.
-/

@[expose] public section
noncomputable section
namespace CatLib.CongruenceProjection
open scoped MatrixGroups InnerProductSpace ComplexConjugate Classical

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
local notation "R" => ZMod N
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V)} {v : V}
local notation "A" => ρ (inversion R)
local notation "B" => ρ (upper 2)
theorem UpperType.joint_normalized (hv : UpperType ρ χ 1 v)
    (quad : χ.IsQuadratic) (even : χ.Even) (ne : 1 < χ.conductor)
    {q : ℝ} (pos : 0 < q) (norm : ‖v‖^2 = q) :
    let x := (inner ℂ v (A v)).re / q
    let y := (inner ℂ (B (A v)) (A v)).re / q
    let c := χ.conductor
    (c = 5 ∨ 8 ≤ c) ∧ x ^ 2 ≤ 1 / c ∧
    (Odd c → |y| ≤ 1 / Real.sqrt c) ∧
    (Even c → 2*|x| + |y| ≤ 2 / Real.sqrt c) ∧
    (c = 5 → |4*x + y| ≤ 3 / Real.sqrt 5) := by
  let X := inner ℂ v (A v) / (q : ℂ)
  let Y := inner ℂ v (A (B (A v))) / (q : ℂ)
  have inv : UpperType ρ χ⁻¹ 1 v := quad.inv.symm ▸ hv
  have joint (l m : ℂ) : Real.sqrt χ.conductor * ‖l * X + m * Y‖ ≤
      jointNumerator χ.conductor (χ.primitiveCharacter 2) l m := by
    unfold X Y
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,norm_div,Complex.norm_real,
      Real.norm_of_nonneg pos.le,← mul_div_assoc,div_le_iff₀ pos,← norm,sq]
    exact hv.joint_bound inv l m
  have sq (u : Rˣ) : (χ.toUnitHom u)^2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,MulChar.coe_toUnitHom,← MulChar.pow_apply_coe,
      quad.sq_eq_one,MulChar.one_apply (Units.isUnit u),Units.val_one]
  have moves : ∃ u, χ.toUnitHom u ≠ 1 := by
    by_contra! h
    have trivial : χ = 1 := MulChar.ext fun u => by
      rw [← MulChar.coe_toUnitHom,h,Units.val_one,MulChar.one_apply (Units.isUnit u)]
    rw [trivial,DirichletCharacter.conductor_one] at ne
    exact lt_irrefl _ ne
  have second : inner ℂ v (A (B (A v))) = conj (inner ℂ (B (A v)) (A v)) := by
    have eq := (A).inner_map_map (A v) (B (A v))
    rw [hv.inversion_sq,show χ (-1) = 1 from even,one_smul] at eq
    exact eq.trans (inner_conj_symm _ _).symm
  simpa only [X,Y,second,Complex.div_ofReal_re,Complex.conj_re] using
    joint_quadratic χ joint even sq moves

set_option maxHeartbeats 650000 in
/-- Two orthogonal contrasts with the same inversion matrix coefficients
force conductor five at the threshold. Averaging the joint bound on
their sum with the odd-level bound on their difference sharpens the
direction (4,1). -/
theorem UpperType.paired_bound {w : V} (hv : UpperType ρ χ 1 v) (hw : UpperType ρ χ 1 w)
    (quad : χ.IsQuadratic) (even : χ.Even) (ne : 1 < χ.conductor)
    (nv : ‖v‖^2 = 2) (nw : ‖w‖^2 = 2) (orth : inner ℂ v w = 0)
    (vw : inner ℂ v (A w) = inner ℂ v (A v))
    (wv : inner ℂ w (A v) = inner ℂ v (A v))
    (ww : inner ℂ w (A w) = inner ℂ v (A v))
    (rot : inner ℂ (B (A w)) (A w) = inner ℂ (B (A v)) (A v))
    (threshold : (inner ℂ v (A v)).re ^ 2 = 1/5) :
    |4*(inner ℂ v (A v)).re / 2 + (inner ℂ (B (A v)) (A v)).re / 2| ≤
      2 / Real.sqrt 5 := by
  have np : ‖v + w‖^2 = 4 := by
    rw [norm_add_sq (𝕜 := ℂ),nv,nw,orth]; norm_num
  have nm : ‖v - w‖^2 = 4 := by
    rw [norm_sub_sq (𝕜 := ℂ),nv,nw,orth]; norm_num
  have hp : UpperType ρ χ 1 (v+w) := by simpa using hv.sub (hw.smul (-1))
  obtain ⟨hc,sq,_,_,joint⟩ := hp.joint_normalized quad even ne (by norm_num) np
  have odd := ((hv.sub hw).joint_normalized quad even ne (by norm_num) nm).2.2.1
  have first : (inner ℂ (v+w) (A (v+w))).re / 4 = (inner ℂ v (A v)).re := by
    simp only [map_add,inner_add_left,inner_add_right,vw,wv,ww,Complex.add_re]
    ring
  rw [first,threshold] at sq
  have five : χ.conductor = 5 := by
    apply hc.resolve_right
    intro le
    have le' : (8:ℝ) ≤ χ.conductor := by exact_mod_cast le
    rw [le_div_iff₀ (by linarith : 0 < (χ.conductor:ℝ))] at sq
    linarith
  specialize joint five
  specialize odd (by rw [five]; exact ⟨2,rfl⟩)
  rw [first] at joint
  rw [five] at odd
  norm_num only [Nat.cast_ofNat] at odd
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    rot,Complex.add_re,Complex.sub_re] at joint odd
  rw [show (3:ℝ)/Real.sqrt 5 = 3*(1/Real.sqrt 5) by ring] at joint
  rw [show (2:ℝ)/Real.sqrt 5 = 2*(1/Real.sqrt 5) by ring]
  obtain ⟨jp,jq⟩ := abs_le.mp joint
  obtain ⟨op,oq⟩ := abs_le.mp odd
  exact abs_le.mpr ⟨by linarith only [jp,op],by linarith only [jq,oq]⟩


end

variable {L : Type*} [Fintype L] {θ : L → ℂ} {S : L → L → ℂ}
    (M : CongruenceMatrices (N := N) θ S)
local notation "A" => M.action (inversion R)
local notation "B" => M.action (upper 2)
local notation "v" => (fun i j : L => basisVector i - basisVector j)

omit [NeZero N] in
theorem CongruenceMatrices.cross (i j k l : L) :
    inner ℂ (v i j) (A (v k l)) = (S k i - S l i) - (S k j - S l j) := by
  rw [inner_sub_left,map_sub]
  have aux (a b : L) : inner ℂ (basisVector a) (A (basisVector b)) = S b a := by
    simpa [basisVector,EuclideanSpace.inner_single_left] using M.inversion_coord b a
  rw [inner_sub_right,inner_sub_right,aux,aux,aux,aux]

theorem CongruenceMatrices.moment_difference (i j : L) (x : ℂ) (b : L → ℤ)
    (row : ∀ l, (S i l - S j l)*x = b l) :
    inner ℂ (B (A (v i j))) (A (v i j)) * ((‖x‖^2 : ℝ) : ℂ) =
      ∑ l, (θ l)⁻¹ ^ 2 * (b l : ℂ)^2 := by
  simpa only [Nat.cast_ofNat] using moment_coord M (A (v i j)) x b
    (by intro l; simp only [map_sub,PiLp.sub_apply,M.inversion_coord,row]) 2

/-- The two contrasts are disjoint, their rows differ by signs, and
all signs on both supports are positive. -/
structure SignedContrast (S : L → L → ℂ) (i j k l : L) (s : L → ℤ) : Prop where
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  sign : ∀ a, s a ^ 2 = 1
  si : s i = 1
  sj : s j = 1
  sk : s k = 1
  sl : s l = 1
  rows : ∀ a, S k a - S l a = s a * (S i a - S j a)

variable {M} {i j k l : L} {s : L → ℤ}
    (copy : SignedContrast S i j k l s)
include copy

omit [Fintype L] in
theorem SignedContrast.row {x : ℂ} {b : L → ℤ} (row : ∀ a, (S i a - S j a)*x = b a)
    (a : L) : (S k a - S l a)*x = (↑(s a * b a) : ℂ) := by
  rw [copy.rows,mul_assoc,row,Int.cast_mul]

variable (M) in
theorem SignedContrast.pair
    (symm : ∀ a b, S a b = S b a)
    {x : ℂ} (nz : x ≠ 0) {b : L → ℤ} (row : ∀ a, (S i a - S j a)*x = b a) :
    inner ℂ (v i j) (v k l) = 0 ∧
    inner ℂ (v i j) (A (v k l)) = inner ℂ (v i j) (A (v i j)) ∧
    inner ℂ (v k l) (A (v i j)) = inner ℂ (v i j) (A (v i j)) ∧
    inner ℂ (v k l) (A (v k l)) = inner ℂ (v i j) (A (v i j)) ∧
    inner ℂ (B (A (v k l))) (A (v k l)) = inner ℂ (B (A (v i j))) (A (v i j)) := by
  have a := copy.rows i
  have c := copy.rows j
  rw [copy.si,Int.cast_one,one_mul] at a
  rw [copy.sj,Int.cast_one,one_mul] at c
  have cross : (S i k - S j k) - (S i l - S j l) = (S i i - S j i) - (S i j - S j j) := by
    rw [symm i k,symm j k,symm i l,symm j l]
    linear_combination a - c
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [inner_sub_left,inner_sub_right,basisVector,EuclideanSpace.inner_single_left,
      copy.ik,copy.il,copy.jk,copy.jl]
  · rw [M.cross,M.cross,a,c]
  · rw [M.cross,M.cross,cross]
  · rw [M.cross,M.cross,copy.rows,copy.rows,copy.sk,copy.sl,Int.cast_one,one_mul,one_mul,cross]
  apply mul_right_cancel₀ (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr nz) :
    ((‖x‖^2 : ℝ) : ℂ) ≠ 0)
  rw [M.moment_difference i j x b row,
    M.moment_difference k l x (fun a => s a * b a) (copy.row row)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Int.cast_pow,mul_pow,copy.sign,one_mul,Int.cast_pow]


end CatLib.CongruenceProjection
