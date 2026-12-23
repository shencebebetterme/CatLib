/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:18:04 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal

/-! # Endomorphism rings of finite sums of simple objects -/

@[expose] public section
namespace CatLib
open CategoryTheory Category Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- A nonzero matrix entry between simple summands would give a
left multiple fixing the first summand, contrary to radical membership. -/
theorem IsFiniteSemisimple.end_jacobson (ss : IsFiniteSemisimple X) :
    Ring.jacobson (End X) = ⊥ := by
  classical
  obtain ⟨n,V,s,⟨e⟩⟩ := ss
  apply eq_bot_iff.mpr
  intro f hf
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff] at hf
  apply Ideal.mem_bot.mpr
  apply End.ext
  apply (cancel_epi e.inv).mp
  apply biproduct.hom_ext'
  intro i
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  simp only [End.zero_asHom,comp_zero,zero_comp]
  let a := biproduct.ι V i ≫ e.inv
  let b := e.hom ≫ biproduct.π V j
  let u := a ≫ f.asHom ≫ b
  suffices h : u = 0 by simpa only [u,a,b,assoc] using h
  by_contra h
  let := s i
  let := s j
  let := (isIso_iff_nonzero u).mpr h
  let g := End.of (b ≫ inv u ≫ a)
  have fix : a ≫ f.asHom ≫ g.asHom = a := by
    change a ≫ f.asHom ≫ b ≫ inv u ≫ a = _
    rw [← assoc f.asHom b,← assoc a (f.asHom ≫ b)]
    exact IsIso.hom_inv_id_assoc u a
  obtain ⟨z,hz⟩ := hf (-g)
  have eq := congrArg (fun t : End X => a ≫ t.asHom) (Ideal.mem_bot.mp hz)
  simp only [End.sub_asHom,End.add_asHom,End.mul_asHom,End.neg_asHom,End.one_asHom,
    End.zero_asHom,Preadditive.comp_sub,Preadditive.comp_add,Preadditive.neg_comp,
    Preadditive.comp_neg,comp_id,comp_zero,← assoc] at eq
  have fix' : (a ≫ f.asHom) ≫ g.asHom = a := by rw [assoc,fix]
  simp only [fix',neg_add_cancel,zero_sub,neg_eq_zero] at eq
  exact h (by rw [show u = a ≫ f.asHom ≫ b from rfl,eq,zero_comp])

theorem IsFiniteSemisimple.end_semisimple (k : Type*) [Field k] [Linear k C]
    [Module.Finite k (X ⟶ X)] (ss : IsFiniteSemisimple X) : IsSemisimpleRing (End X) := by
  let : FiniteDimensional k (End X) := End.linearEquiv.symm.finiteDimensional
  let : IsArtinianRing (End X) := isArtinian_of_tower k inferInstance
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr ss.end_jacobson

end CatLib
