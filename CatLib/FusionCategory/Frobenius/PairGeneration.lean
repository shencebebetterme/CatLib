/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:31:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeEqual

/-! # Generators of the stabilizer with exactly two colors

After moving the equal pair to the first two positions, the endpoint
permutation is either the identity or the transposition of this pair.
Its kernel is already generated inside the subgroup containing a² and b.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I : Type*} {w : Fin 3 → I}

theorem perm_two (p : Equiv.Perm (Fin 3)) (h : p 2 = 2) :
    p = 1 ∨ p = Equiv.swap 0 1 := by
  have d := p.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have e := p.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have f := p.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  rw [h] at e f
  simp only [ne_eq,Fin.ext_iff] at d e f
  by_cases z : p 0 = 0
  · have k : p 1 = 1 := by simp only [Fin.ext_iff] at z ⊢; omega
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact z
    · exact k
    · exact h
  have k : p 1 = 0 := by simp only [Fin.ext_iff] at z ⊢; omega
  have l : p 0 = 1 := by simp only [Fin.ext_iff] at z ⊢; omega
  right
  apply Equiv.ext
  intro i
  fin_cases i
  · exact l
  · exact k
  · exact h

private theorem endpoints (diff : ¬ ∀ i j, w i = w j)
    (t : GroupOn 3) (ht : MulAut.conj t b ∈ stabilizer w) (g : stabilizer w) :
    endpointPerm 3 g.val = 1 ∨ endpointPerm 3 g.val = endpointPerm 3 (MulAut.conj t b) := by
  let σ := endpointPerm 3 t
  let u := w ∘ σ
  let p := σ⁻¹ * endpointPerm 3 g.val * σ
  have sw : endpointPerm 3 b = Equiv.swap 0 1 := by
    rw [b,endpointPerm,lift_generator]; rfl
  have eq : endpointPerm 3 (MulAut.conj t b) = σ * Equiv.swap 0 1 * σ⁻¹ := by
    change endpointPerm 3 (t*b*t⁻¹) = _
    rw [map_mul,map_mul,map_inv,sw]
  have pair : u 1 = u 0 := by
    have k : w (endpointPerm 3 (MulAut.conj t b) (σ 0)) = w (σ 0) := congrFun ht _
    rw [eq,Equiv.Perm.mul_apply,show σ⁻¹ (σ 0) = 0 from σ.symm_apply_apply _,Equiv.Perm.mul_apply,
      Equiv.swap_apply_left] at k
    exact k
  have ne : u 2 ≠ u 0 := by
    intro e
    apply diff
    have all (i) : u i = u 0 := by fin_cases i; rfl; exact pair; exact e
    intro i j
    obtain ⟨x,rfl⟩ := σ.surjective i
    obtain ⟨y,rfl⟩ := σ.surjective j
    exact (all x).trans (all y).symm
  have fix : p 2 = 2 := by
    have e : u (p 2) = u 2 := by
      change w (σ (σ⁻¹ (endpointPerm 3 g.val (σ 2)))) = w (σ 2)
      rw [show ∀ i, σ (σ⁻¹ i) = i from σ.apply_symm_apply]
      exact congrFun g.property _
    rcases (show p 2 = 0 ∨ p 2 = 1 ∨ p 2 = 2 by simp only [Fin.ext_iff]; omega) with h|h|h
    · exact (ne (h ▸ e.symm)).elim
    · rw [h,pair] at e; exact (ne e.symm).elim
    exact h
  have r : endpointPerm 3 g.val = σ * p * σ⁻¹ := by unfold p; group
  rw [r,eq]
  rcases perm_two p fix with e|e
  · left; rw [e,mul_one,mul_inv_cancel]
  · right; rw [e]

theorem pair_generate (diff : ¬ ∀ i j, w i = w j) (t : GroupOn 3)
    {x y : stabilizer w} (hx : x.val = MulAut.conj t (a^2)) (hy : y.val = MulAut.conj t b)
    (K : Subgroup (stabilizer w)) (u : x ∈ K) (v : y ∈ K) : ⊤ ≤ K := by
  let f := (MulAut.conj t).toMonoidHom
  have le := contains_pure ((K.map (stabilizer w).subtype).comap f) ⟨x,u,hx⟩ ⟨y,v,hy⟩
  have pure (g : stabilizer w) (h : endpointPerm 3 g.val = 1) : g ∈ K := by
    have mem := le ((inferInstance : (endpointPerm 3).ker.Normal).conj_mem _
      (show g.val ∈ (endpointPerm 3).ker from h) t⁻¹)
    obtain ⟨z,hz,eq⟩ := mem
    change z.val = t * (t⁻¹ * g.val * (t⁻¹)⁻¹) * t⁻¹ at eq
    rw [inv_inv,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right] at eq
    exact (show z = g from Subtype.ext eq) ▸ hz
  intro g _
  rcases endpoints diff t (hy ▸ y.property) g with e|e
  · exact pure g e
  have h : g*y⁻¹ ∈ K := by
    apply pure
    rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,hy,e,mul_inv_cancel]
  simpa using K.mul_mem h v

end CatLib.Frobenius.External.Three
