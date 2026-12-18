/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:56:48 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Crossing

/-! # Computing the twisted braid action on tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open CategoryTheory MonoidalCategory BraidedCategory GradedVec TwistedGradedVec ArtinBraid
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {X Y Z : Center (TwistedGradedVec ω h)}
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
local notation "C" => Center (TwistedGradedVec ω h)
variable [Fintype G] (t : ∀ a b c, ω a b c ^ Fintype.card G = 1) {n : ℕ}

include t in
theorem phase_torsion (i : ℕ) (w : Word G n) : phaseAux ω i w ^ Fintype.card G = 1 := by
  induction n generalizing i with
  | zero => rw [phaseAux,one_pow]
  | succ n ih =>
    cases i with
    | succ i => rw [phaseAux]; exact ih i (tail w)
    | zero =>
      cases n with
      | zero => rw [phaseAux,one_pow]
      | succ n => simp only [phaseAux,factor,doubleTheta,div_pow,mul_pow,t,mul_one,div_one]

def phase (i : Fin (n-1)) (w : Word G n) : Root k G :=
  ⟨phaseAux ω i w,phase_torsion t _ _⟩

abbrev operator (X : Center (TwistedGradedVec ω h)) (n : ℕ) :=
  (action X (𝟙_ (Center (TwistedGradedVec ω h))) n).comp (braid n)

def evaluate (u : Fiber (𝟙_ (Center (TwistedGradedVec ω h))) 1)
    (x : Fin n → Label X) (v : Word G n × Root k G) : Vec (power X n) :=
  shift v.2.val (pack u x v.1)

include t in
/-- A braid word permutes the vector labels by its endpoints and acts
monomially on the degree and transport records. -/
theorem compute (b : Script n) (u : Fiber (𝟙_ C) 1) (x : Fin n → Label X)
    (v : Word G n × Root k G) :
    send (operator X n b).asIso.hom (evaluate u x v) =
      evaluate u (fun j => x ((ends n b)⁻¹ j)) ((model (phase t) b).val v) := by
  induction b using FreeGroup.induction_on generalizing x v with
  | one =>
    rw [map_one,map_one,map_one]
    rfl
  | of i =>
    obtain ⟨w,z⟩ := v
    change send (action X (𝟙_ C) n (generator n i)).asIso.hom _ = _
    rw [action_generator,model_of,ends_of]
    change send (crossing X (𝟙_ C) n i.val).hom (shift z.val (pack u x w)) = _
    rw [send_shift,send_generator,shift_mul]
    unfold evaluate
    simp only [exchange,Equiv.Perm.inv_def,Equiv.symm_swap]
    rfl
  | inv_of i ih =>
    apply inj_send (operator X n (.of i)).asIso
    rw [← send_comp,map_inv,ih,map_inv,map_inv,Subgroup.coe_inv,inv_inv,
      ← Equiv.Perm.mul_apply,mul_inv_cancel]
    change send ((operator X n (.of i)).asIso.inv ≫ (operator X n (.of i)).asIso.hom) _ = _
    rw [Iso.inv_hom_id,send_id]
    simp only [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply]
  | mul a b ha hb =>
    rw [map_mul,map_mul,map_mul,Subgroup.coe_mul,mul_inv_rev]
    change send ((operator X n b).asIso.hom ≫ (operator X n a).asIso.hom) _ = _
    rw [send_comp,hb,ha]; rfl

include t in
theorem kernel (b : Script n) (he : ends n b = 1) (hm : model (phase t) b = 1) :
    operator X n b = 1 := by
  apply Aut.ext
  apply Iso.ext
  apply pack_ext
  intro u x w
  have e := compute t b u x (w,1)
  rw [he,hm] at e
  change send (operator X n b).asIso.hom (pack u x w) = pack u x w
  simpa only [evaluate, Subgroup.coe_one, inv_one, Equiv.Perm.one_apply,shift_one] using e

end CatLib.TwistedBraid
