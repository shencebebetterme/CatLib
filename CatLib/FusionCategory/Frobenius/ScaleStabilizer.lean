/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:26:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineScales

/-! # Rescaling simple lines preserves associators and braidings

The proof only uses the support equations on the relevant slots.
For the braiding we verify these equations before extending scalars.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory FusionMultiplicity FusionMultiplicity.Rules Matrix Slots
open scoped Kronecker Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k]

namespace LineScales
open BraidCoordinates FusionChannels

theorem fixed {J : Type} [Fintype J] [DecidableEq J] (u v : (Matrix J J k)ˣ)
    (P Q X : Matrix J J k) (t : k)
    (hp : u.val * P = t • P) (hq : Q * v.val = t • Q) (hx : P * X * Q = X) :
    u.val * X * v.inv = X := by
  have he : u.val * X = X * v.val := by
    calc
      u.val * X = u.val * (P * X * Q) := by rw [hx]
      _ = P * X * Q * v.val := by
        rw [← mul_assoc, ← mul_assoc, hp, Matrix.smul_mul, Matrix.smul_mul,
          mul_assoc (P * X) Q, hq, Matrix.mul_smul]
      _ = X * v.val := by rw [hx]
  rw [he,mul_assoc,v.val_inv,mul_one]

variable (s : LineScales N k)

theorem recoupling (A : N.Recoupling k) : s.gauge • A = A := by
  apply Recoupling.ext_blocks
  · funext a b c d x y
    rw [Recoupling.smul_forward]
    exact fixed _ _ _ _ _ _ (s.left a b c d x)
      ((rightGauge_comm s.gauge a b c d y).eq.symm.trans (s.right a b c d y))
      (A.blockEquations.supportF a b c d x y)
  · funext a b c d x y
    rw [Recoupling.smul_backward]
    exact fixed _ _ _ _ _ _ (s.right a b c d y)
      ((leftGauge_comm s.gauge a b c d x).eq.symm.trans (s.left a b c d x))
      (A.blockEquations.supportG a b c d x y)

theorem unsupported (a b c : I) (j : M) (h : ¬ N.allows a b c j)
    (x : Fiber (pair N k a b) c) : coord N a b c j x = 0 := by
  have he : coord (k := k) N a b c j = 0 := by
    apply gen_ext
    intro i
    rw [coord_gen,mask,diagonal_apply]
    by_cases e : i = j
    · subst i
      simp [h]
    · simp [e]
  rw [he]
  rfl

theorem braid_map {L : Type} [Field L] (r : L →+* k) (A : N.Recoupling L)
    (B : BraidedCategory A.Space) :
    (data N).act s.gauge (r ∘ braid A B) = r ∘ braid A B := by
  have h (a b c : I) :
      N.mask k a b c * block (r ∘ braid A B) a b c * N.mask k b a c =
        block (r ∘ braid A B) a b c := by
    ext i j
    simp only [mask,mul_diagonal,diagonal_mul,block,of_apply,Function.comp_apply,braid,entries]
    by_cases hi : N.allows a b c i
    · by_cases hj : N.allows b a c j
      · simp [hi,hj]
      · simp [unsupported b a c j hj]
    · simp [gen,Rules.pure,hi]
  funext ⟨a,b,c,i,j⟩
  have he : s.ratio b a c = s.ratio a b c := by rw [ratio,ratio,mul_comm (s.z b)]
  have hm := s.mask_mul b a c
  rw [he] at hm
  exact congrArg (fun m : Matrix M M k => m i j)
    (fixed _ _ _ _ _ _ (s.mul_mask a b c) hm (h a b c))

end LineScales
end CatLib.Frobenius
