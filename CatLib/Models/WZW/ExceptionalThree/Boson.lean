/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:12:43 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Bending
public import CatLib.Models.WZW.ExceptionalThree.Fixed

/-! # A braid-invariant operation supported on the two twist-free channels -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open Category BraidedCategory MonoidalLinear ThreeStrands
open scoped Classical

namespace Channels
variable (c : Channels)

def braid : Braid (V J) where
  b := c.basis
  A := act J (first J)
  D := act J (half J)
  z := eigen
  eig := c.eigenvector
  sq := eigen_sq
  tr := eigen_trace
  half := involution J R trivial
  cube := third J R trivial
  row := c.row
  col := c.column 1

theorem symmetric : (β_ J J).hom ≫ c.q = c.q ∧
    (β_ J J).hom ≫ c.proj 5 = c.proj 5 := by
  have z : eigen = spectrum 1 := c.braid.positive
  rw [c.q_eigen,eigen_out,z,show spectrum 1 0 = 1 from rfl,
    show spectrum 1 5 = 1 from rfl,one_smul,one_smul]
  exact ⟨rfl,rfl⟩

theorem invariant :
    ∃ q : J ⊗ J ⟶ 𝟙_ S, q ≠ 0 ∧ (β_ J J).hom ≫ q = q ∧
      act J (half J) (q ▷ J ≫ (λ_ J).hom + c.proj 5 ▷ J ≫ c.proj 5) =
        q ▷ J ≫ (λ_ J).hom + c.proj 5 ▷ J ≫ c.proj 5 := by
  obtain ⟨x,y,hx,hy,t⟩ := c.braid.fixed
  obtain ⟨a,ha,e⟩ := c.vacuum
  obtain ⟨b,hb,f⟩ := c.last
  change act J (half J) (x • c.basis 0 + y • c.basis 5) =
    x • c.basis 0 + y • c.basis 5 at t
  rw [e,f,smul_smul,smul_smul] at t
  let u := (y*b)⁻¹ * (x*a)
  refine ⟨u • c.q,smul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero hy hb))
    (mul_ne_zero hx ha)) c.q_ne,by rw [Linear.comp_smul,c.symmetric.1],?_⟩
  have h := congrArg ((y*b)⁻¹ • ·) t
  rw [←map_smul,smul_add,inv_smul_smul₀ (mul_ne_zero hy hb),smul_smul] at h
  rw [smul_whiskerRight,Linear.smul_comp]
  exact h

theorem trivalent : Module.finrank ℂ (triple J ⟶ 𝟙_ S) = 1 := by
  obtain ⟨c⟩ := channels
  let _ := c.pairing.some
  exact (tensorRightHomLinearEquiv ℂ (J ⊗ J) J J (𝟙_ S)).finrank_eq.trans
    ((Linear.homCongr ℂ (Iso.refl _) (λ_ J)).finrank_eq.trans
      ((simple_hom_finrank_swap ℂ J _).symm.trans (square 5)))

theorem nonzero {q : J ⊗ J ⟶ 𝟙_ S} (n : q ≠ 0) : c.proj 5 ▷ J ≫ q ≠ 0 := by
  intro h
  have v := congrArg (fun f => c.inc 5 ▷ J ≫ f) h
  simp only [←comp_whiskerRight_assoc,c.retr,id_whiskerRight,id_comp,comp_zero] at v
  exact n v

end Channels
end CatLib.WZW.ExceptionalThree
