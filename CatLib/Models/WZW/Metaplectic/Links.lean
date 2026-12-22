/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:34:39 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Chain
public import CatLib.Models.WZW.Fields.CentralPhase
public import CatLib.Modular.OrderTwoRows
public import CatLib.Models.WZW.Fields.Cyclotomic

/-! # Orthogonal level-two link entries from vector characters -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

open Corner FusionCenter

def link (a b : L) :=
  (RibbonCategory.ribbon (C := W t k)).sMatrix ℂ
    ((quantumModel t k).labels a) ((quantumModel t k).labels b)

theorem swap (a b : L) : link a b = link b a := sMatrix_swap _ _ _

theorem formula (a b : L) : link a b = (χ) a b * b.qdim := by
  rw [characterBasis_apply]
  exact quantumModel_character a b

theorem unit (x : L) : link O x = (x.qdim : ℂ) := by
  rw [formula,characterBasis_apply,character_vacuum]
  simp

theorem corner {a : Weight t 1} (p : Integral a) (x : L) :
    link (along a k) x = value a x * (x.qdim : ℂ) := by
  rw [swap,formula,characterBasis_apply,Corner.character p,Corner.qdim p,
    Complex.ofReal_one,mul_one]
  rfl

theorem half_turn {d : ℕ} (p : 0 < d) : zeta (2*d)^d = -1 := by
  have nz : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  rw [zeta,← Complex.exp_nat_mul]
  push_cast
  rw [show (d:ℂ) * (2 * Real.pi * Complex.I / (2*d)) = Real.pi * Complex.I by
    field_simp,Complex.exp_pi_mul_I]

theorem cosine (d i j : ℕ) : zeta d ^ (i*j) + (zeta d ^ (i*j))⁻¹ =
    2 * (Real.cos (2 * i * j * Real.pi / d) : ℂ) := by
  rw [Complex.ofReal_cos,Complex.cos,zeta,← Complex.exp_nat_mul,← Complex.exp_neg]
  push_cast
  rw [show 2*(i:ℂ)*j*Real.pi/d*Complex.I = i*j*(2*Real.pi*Complex.I/d) by ring]
  ring_nf

namespace Chain
variable {v : Weight t k} {γ : ℕ → Weight t k}
  (p : Chain v γ m)

theorem phases {a : Weight t 1} (h : Integral a)
    (i : ℕ) (hi : i ≤ m+1) (x : L) (hx : x ∈ p.block i) :
    Corner.value a x = Corner.value a v ^ (if i = 0 then 2 else i) := by
  induction i generalizing x with
  | zero =>
    have e := p.left 1 le_rfl p.pos x hx
    rw [p.start] at e
    rw [selection h e,ite_eq_left rfl,sq]
  | succ i ih =>
    rw [ite_eq_right (by omega)]
    by_cases r : i = 0
    · subst i
      rw [p.inner 1 le_rfl p.pos,mem_singleton,p.start] at hx
      rw [hx,pow_one]
    have e := p.right i (by omega) (by omega) x hx
    have b := ih (by omega) (γ i) (by rw [p.inner i (by omega) (by omega)]; simp)
    rw [selection h e,b,ite_eq_right r,pow_succ']

theorem initial {a : Weight t 1} (h : Integral a) (z : Corner.value a v = 1)
    (e : p.block 0 = {O,along a k}) (ne : O ≠ along a k)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) : p.value 0 (γ i) = 2 := by
  have r := p.phases h i (by omega) (γ i) (by simp [p.inner i lo hi])
  rw [z,one_pow] at r
  have b := corner h (γ i)
  rw [r,one_mul,formula] at b
  have u := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (γ i).qdim_pos.ne')
    (b.trans (one_mul _).symm)
  rw [value,e,sum_pair ne,u,characterBasis_apply,character_vacuum]
  simp; norm_num

include p in
theorem block_link {d : ℕ} (z : (χ) v v = zeta d + (zeta d)⁻¹)
    (u : ∀ i, 1 ≤ i → i ≤ m → p.value 0 (γ i) = 2)
    (i j : ℕ) (ilo : 1 ≤ i) (ihi : i ≤ m) (jlo : 1 ≤ j) (jhi : j ≤ m) :
    link (γ i) (γ j) = 4 * (Real.cos (2 * i * j * Real.pi / d) : ℂ) := by
  have nz : zeta d ≠ 0 := Complex.exp_ne_zero _
  have e := p.powers v (zeta d) nz (by simpa [p.start] using u 1 le_rfl p.pos) z i (by omega)
  rw [p.value_eq i ilo ihi] at e
  have g := swap v (γ i)
  rw [formula,formula,p.two,p.dimension _ ilo ihi,e] at g
  have f := mul_right_cancel₀ (by norm_num : ((2:ℝ) : ℂ) ≠ 0) g
  have r := p.powers (γ i) (zeta d ^ i) (pow_ne_zero _ nz) (u i ilo ihi) f j (by omega)
  rw [p.value_eq _ jlo jhi,← pow_mul,cosine] at r
  rw [swap,formula,r,p.dimension i ilo ihi]
  push_cast
  ring

end Chain
end CatLib.WZW.Metaplectic
