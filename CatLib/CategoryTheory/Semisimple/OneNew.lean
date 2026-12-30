/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:06:54 +08:00
-/
module

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:47:53 +08:00
-/

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Additive induction through a semisimple object

A map which vanishes on every simple absent from a second object
is an additive combination of maps through that object. If one new
constituent occurs with multiplicity one, the scalar maps suffice to
make up the difference. There is no monoidal or characteristic hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

/-- Resolve a map into a sum of maps through representatives of simples. -/
theorem IsFiniteSemisimple.hom_induction (s : IsFiniteSemisimple X)
    (p : (X ⟶ Z) → Prop) (zero : p 0) (add : ∀ f g, p f → p g → p (f + g))
    (simple : ∀ (i : SimpleClass C) (a : X ⟶ i.rep) (b : i.rep ⟶ Z), p (a ≫ b))
    (f : X ⟶ Z) : p f := by
  obtain ⟨n,v,⟨e⟩⟩ := s.exists_rep_decomposition
  let V (i : Fin n) := (v i).rep
  have total : (∑ i, (e.hom ≫ biproduct.π V i) ≫ biproduct.ι V i ≫ e.inv ≫ f) = f := by
    simp only [assoc, ← Preadditive.comp_sum]
    simp_rw [← assoc (biproduct.π V _) (biproduct.ι V _) (e.inv ≫ f)]
    rw [← Preadditive.sum_comp, biproduct.total, id_comp, Iso.hom_inv_id_assoc]
  rw [← total]
  exact Finset.sum_induction _ p add zero (fun i _ => simple (v i) _ _)

/-- It suffices to prove an additive property on composites through
`Y` if the map vanishes on simple summands missing from `Y`. -/
theorem IsFiniteSemisimple.factor_induction (s : IsFiniteSemisimple X)
    (t : IsFiniteSemisimple Y) (p : (X ⟶ Z) → Prop) (zero : p 0)
    (add : ∀ f g, p f → p g → p (f + g))
    (factor : ∀ (a : X ⟶ Y) (b : Y ⟶ Z), p (a ≫ b)) (f : X ⟶ Z)
    (support : ∀ (i : SimpleClass C) (b : i.rep ⟶ X),
      b ≫ f ≠ 0 → ∃ u : i.rep ⟶ Y, u ≠ 0) : p f := by
  suffices p (𝟙 X ≫ f) by simpa using this
  apply s.hom_induction (fun u => p (u ≫ f)) (by simpa using zero)
    (fun u v hu hv => by rw [Preadditive.add_comp]; exact add _ _ hu hv)
  intro i a b
  by_cases h : b ≫ f = 0
  · rwa [assoc,h,comp_zero]
  obtain ⟨u,hu⟩ := support i b h
  obtain ⟨v,r⟩ := t.simple_map_retract hu
  have l := factor (a ≫ u) (v ≫ b ≫ f)
  rwa [assoc,← assoc u,r,id_comp,← assoc] at l

namespace Semisimple

variable {k : Type*} [Field k] [Linear k C] [LocallyFinite k C]

/-- Outside the support of V there is at most one constituent of U,
and it occurs with multiplicity one. -/
def OneNew (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C] (U V : C) :=
  ∃ i : SimpleClass C, ∀ j : SimpleClass C, 0 < Module.finrank k (j.rep ⟶ U) →
    0 < Module.finrank k (j.rep ⟶ V) ∨ (j = i ∧ Module.finrank k (j.rep ⟶ U) = 1)

private theorem scalar_remainder (h : OneNew k X Y) (f : X ⟶ X) :
    ∃ c : k, ∀ j : SimpleClass C, ∀ a : j.rep ⟶ X,
      0 < Module.finrank k (j.rep ⟶ Y) ∨ a ≫ (f - c • 𝟙 X) = 0 := by
  obtain ⟨i,h⟩ := h
  have scalar : ∃ c : k, Module.finrank k (i.rep ⟶ X) = 1 →
      ∀ a : i.rep ⟶ X, a ≫ f = c • a := by
    by_cases dim : Module.finrank k (i.rep ⟶ X) = 1
    · obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 <
        Module.finrank k (i.rep ⟶ X) by omega)
      have span := (finrank_eq_one_iff_of_nonzero' u hu).mp dim
      obtain ⟨c,hc⟩ := span (u ≫ f)
      refine ⟨c,fun _ a => ?_⟩
      obtain ⟨r,rfl⟩ := span a
      rw [Linear.smul_comp,← hc,smul_comm]
    exact ⟨0,fun e => (dim e).elim⟩
  obtain ⟨c,hc⟩ := scalar
  refine ⟨c,fun j a => ?_⟩
  by_cases z : a = 0
  · right; rw [z,Limits.zero_comp]
  rcases h j (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨a,z⟩) with p | ⟨rfl,d⟩
  · exact Or.inl p
  right
  rw [Preadditive.comp_sub,Linear.comp_smul,comp_id,hc d,sub_self]

/-- Endomorphisms of a step of the tower are generated additively by
scalars and morphisms factoring through the preceding step of the same parity. -/
theorem OneNew.induction (h : OneNew k X Y) (s : IsFiniteSemisimple X)
    (t : IsFiniteSemisimple Y) (p : (X ⟶ X) → Prop)
    (zero : p 0) (add : ∀ f g, p f → p g → p (f + g))
    (scalar : ∀ c : k, p (c • 𝟙 X)) (factor : ∀ (u : X ⟶ Y) (v : Y ⟶ X), p (u ≫ v))
    (f : X ⟶ X) : p f := by
  obtain ⟨c,hc⟩ := scalar_remainder h f
  let g := f - c • 𝟙 X
  suffices t : p g by
    have l := add g _ t (scalar c)
    rwa [show g + c • 𝟙 X = f from sub_add_cancel _ _] at l
  apply s.factor_induction t p zero add factor g
  intro i b h
  exact Module.finrank_pos_iff_exists_ne_zero.mp ((hc i b).resolve_right h)

end Semisimple
end CatLib
