/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:15:22 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TraceCategory
public import CatLib.Models.VerlindeTwo.QuantumRecoupling
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Binary fusion in the trace quotient

The alcove channels form a genuine biproduct after passing to the
quotient. Orthogonality already holds before projection. For totality,
we use the trace against every return intertwiner, including the
non-scalar ones on tensor products crossing the affine wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits Weight QuantumSL2Generator CatLib.QuantumSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c d : Weight)

/-- The full tensor product before projection. -/
def pair : Summand hq := QuantumSL2.Generators.Summand.ofWord (alcoveGenerators hq) (.append (.single a) b)

variable [CharZero k]

def rawInc : alcove hq c ⟶ pair hq a b :=
  ⟨inc q a b c,inc_divided hq a b c⟩

def rawProj : pair hq a b ⟶ alcove hq c :=
  ⟨proj q a b c,proj_divided hq a b c⟩

/-- Inclusion in the quotient, extended by zero off the allowed channels. -/
def channelInc : (project hq).obj (alcove hq c) ⟶ (project hq).obj (pair hq a b) :=
  (project hq).map (rawInc hq a b c)

/-- Projection in the quotient, extended by zero off the allowed channels. -/
def channelProj : (project hq).obj (pair hq a b) ⟶ (project hq).obj (alcove hq c) :=
  (project hq).map (rawProj hq a b c)

theorem channelInc_zero (h : ¬ channel a b c) : channelInc hq a b c = 0 := by
  rw [channelInc,← (project hq).map_zero]
  exact congrArg _ (Subtype.ext (inc_zero q h))

theorem channelProj_zero (h : ¬ channel a b c) : channelProj hq a b c = 0 := by
  rw [channelProj,← (project hq).map_zero]
  exact congrArg _ (Subtype.ext (proj_zero q h))

theorem channel_retract (h : channel a b c) :
    channelInc hq a b c ≫ channelProj hq a b c = 𝟙 _ := by
  rw [channelInc,channelProj,← Functor.map_comp,← (project hq).map_id]
  exact congrArg _ (Subtype.ext (retract hq a b c h))

theorem channel_orthogonal (h : c ≠ d) :
    channelInc hq a b c ≫ channelProj hq a b d = 0 := by
  rw [channelInc,channelProj,← Functor.map_comp,← (project hq).map_zero]
  exact congrArg _ (Subtype.ext (orthogonal hq a b d c h.symm))

private theorem sum_weights {P : Type*} [AddCommMonoid P] (f : Weight → P) :
    (∑ c, f c) = f vacuum + f spin + f vector := by
  rw [show (Finset.univ : Finset Weight) = {vacuum,spin,vector} by decide]
  simp [add_assoc]

/-- The complement vanishes in the actual categorical trace quotient. -/
theorem channel_total :
    (∑ c, channelProj hq a b c ≫ channelInc hq a b c) = 𝟙 _ := by
  let F (c : Weight) := rawProj hq a b c ≫ rawInc hq a b c
  have hz : (project hq).map (𝟙 (pair hq a b) - (F vacuum + F spin + F vector)) = 0 := by
    apply ((qtrace hq).map_zero_iff _).mpr
    intro t
    rw [(qtrace hq).cyclic]
    have ht : DividedIntertwines (pair hq a b).act (pair hq a b).act t.val := t.property
    exact complement_negligible hq a b t.val (ht.basic E).symm
  rw [(project hq).map_sub,(project hq).map_id,(project hq).map_add,(project hq).map_add,sub_eq_zero] at hz
  rw [sum_weights]
  simpa only [F,Functor.map_comp,channelProj,channelInc] using hz.symm

/-- The actual surviving summands of the tensor product. -/
def channelFamily (i : {c // channel a b c}) : Quotient hq :=
  (project hq).obj (alcove hq i.val)

/-- Orthogonal channel maps give a bicone indexed just by admissible outputs. -/
def channelBicone : Bicone (channelFamily hq a b) where
  pt := (project hq).obj (pair hq a b)
  π i := channelProj hq a b i.val
  ι i := channelInc hq a b i.val
  ι_π i j := by
    by_cases e : i = j
    · subst j
      simpa [channelFamily] using channel_retract hq a b i.val i.property
    · rw [dite_eq_right e]
      exact channel_orthogonal hq a b i.val j.val (fun h => e (Subtype.ext h))

/-- Fusion as a biproduct in the quantum trace quotient. -/
def channelIsBilimit : (channelBicone hq a b).IsBilimit := by
  apply isBilimitOfTotal
  have h := channel_total hq a b
  have he : (∑ c : {c // ¬ channel a b c},
      channelProj hq a b c.val ≫ channelInc hq a b c.val) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [channelProj_zero hq _ _ _ c.property,zero_comp]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => channel a b c = true),he,add_zero] at h
  exact h

end CatLib.VerlindeTwo.Summand
