/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:10:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonRotation

/-! # Permutations on five diagonal twists

The square of a half twist conjugates the entire diagram by the
corresponding entry. Cyclic rotation then supplies the other
three Artin generators and their relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pentagon
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

namespace Diagram
variable (p : Diagram G)

def map (f : G →* G) : Diagram G where
  a := f p.a
  b := f p.b
  c := f p.c
  d := f p.d
  e := f p.e
  ac := p.ac.map f
  bd := p.bd.map f
  ce := p.ce.map f
  da := p.da.map f
  eb := p.eb.map f
  rel := by simpa only [map_mul,map_inv] using p.rel.map f

def conj (g : G) := p.map (MulAut.conj g).toMonoidHom

theorem conj_mul (g h : G) : p.conj (g*h) = (p.conj h).conj g := by
  apply Diagram.ext <;> simp [conj,map,MulAut.conj_apply,mul_assoc]

@[simp] theorem conj_one : p.conj 1 = p := by
  apply Diagram.ext <;> simp [conj,map]

theorem turn_square : p.turn.turn = p.conj p.a := by
  have h {x y : G} (c : Commute x p.a) (d : Commute x y) :
      x*(x*y⁻¹*p.a⁻¹)⁻¹*p.a⁻¹ = p.a*y*p.a⁻¹ := by
    rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,← mul_assoc,c.eq,
      mul_assoc p.a,← mul_assoc x y,d.eq,mul_inv_cancel_right]
  apply Diagram.ext
  · exact (mul_inv_cancel_right p.a p.a).symm
  · exact h p.da p.bd.symm
  · exact (p.ac.eq.symm ▸ (mul_inv_cancel_right p.c p.a).symm : p.c = p.a*p.c*p.a⁻¹)
  · exact (p.da.eq ▸ (mul_inv_cancel_right p.d p.a).symm : p.d = p.a*p.d*p.a⁻¹)
  · exact h p.ac.symm p.ce

theorem turn_conj (g : G) : (p.conj g).turn = p.turn.conj g := by
  apply Diagram.ext <;> simp only [conj,map,turn,map_mul,map_inv]

end Diagram

def R : Equiv.Perm (Diagram G) where
  toFun := Diagram.rot
  invFun p := p.rot.rot.rot.rot
  left_inv _ := rfl
  right_inv _ := rfl

def A : Equiv.Perm (Diagram G) where
  toFun := Diagram.turn
  invFun p := p.turn.conj p.a⁻¹
  left_inv p := by
    change p.turn.turn.conj p.a⁻¹ = p
    rw [p.turn_square,← Diagram.conj_mul,inv_mul_cancel,Diagram.conj_one]
  right_inv p := by
    change (p.turn.conj p.a⁻¹).turn = p
    rw [Diagram.turn_conj,p.turn_square,← Diagram.conj_mul,inv_mul_cancel,Diagram.conj_one]

def B : Equiv.Perm (Diagram G) := R⁻¹ * A * R
def C : Equiv.Perm (Diagram G) := R⁻¹ * B * R
def D : Equiv.Perm (Diagram G) := R⁻¹ * C * R

variable (G)
local notation "α" => A (G := G)
local notation "β" => B (G := G)
local notation "γ" => C (G := G)
local notation "δ" => D (G := G)
local notation "ρ" => R (G := G)

theorem cycle : δ*γ*β*α = ρ := Equiv.ext Diagram.cycle

theorem farAC : Commute α γ := (show Commute γ α from Equiv.ext Diagram.swap_far).symm

theorem farBD : Commute β δ := (farAC G).map (MulAut.conj (ρ⁻¹)).toMonoidHom

theorem farAD : Commute α δ := by
  have h := (farAC G).map (MulAut.conj (ρ*ρ)).toMonoidHom
  exact h.symm

theorem nearAB : α*β*α = β*α*β := by
  have h : α*ρ = ρ*β := by rw [B,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  rw [← cycle G] at h
  simp only [← mul_assoc] at h
  rw [(farAD G).eq,mul_assoc δ α γ,(farAC G).eq] at h
  simp only [mul_assoc] at h
  rw [mul_assoc,mul_assoc β]
  exact mul_left_cancel (mul_left_cancel h)

theorem nearBC : β*γ*β = γ*β*γ := by
  have h := congrArg (MulAut.conj ρ⁻¹) (nearAB G)
  simp only [map_mul] at h
  exact h

theorem nearCD : γ*δ*γ = δ*γ*δ := by
  have h := congrArg (MulAut.conj ρ⁻¹) (nearBC G)
  simp only [map_mul] at h
  exact h

open ArtinBraid

def letters : Fin (5-1) → Equiv.Perm (Diagram G) := ![α,β,γ,δ]

/-- The inverse half twists give a left action, since the changes of
coordinates above act by precomposition. -/
def action : GroupOn 5 →* Equiv.Perm (Diagram G) := by
  apply lift (fun i => (letters G i)⁻¹)
  · intro i j h
    fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
    · exact (farAC G).inv_inv.eq
    · exact (farAD G).inv_inv.eq
    · exact (farBD G).inv_inv.eq
  intro i j h
  suffices letters G i * letters G j * letters G i = letters G j * letters G i * letters G j by
    simpa only [mul_inv_rev,mul_assoc] using congrArg Inv.inv this
  fin_cases i <;> fin_cases j <;> try exact absurd h (by decide)
  · exact nearAB G
  · exact nearBC G
  · exact nearCD G

@[simp] theorem action_gen (i : Fin (5-1)) : action G (generator 5 i) = (letters G i)⁻¹ :=
  lift_generator _ _ _ i

end CatLib.Frobenius.Pentagon
