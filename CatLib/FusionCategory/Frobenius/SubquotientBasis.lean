/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:19:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UltrametricBasis
public import CatLib.FusionCategory.Frobenius.EndpointLoss
import all CatLib.NumberTheory.UltrametricDeterminant

/-! # Subquotient norms on multiplicity spaces

First take a quotient by the outer filtration, restrict to the middle
subobject, then take the quotient by the contraction. Each final vector
has a single representative realizing the induced norm. This order is
essential for the projection estimate of §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Module
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {w : AbsoluteValue k ℝ≥0}
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)

section Linear
variable {V W U Z : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] [Module.Finite k U]
    [AddCommGroup Z] [Module k Z] [Module.Finite k Z]

include hc hr in
/-- Take the norm induced along a quotient, a restriction and a quotient,
in that order. The conclusion records the minimizing representatives. -/
theorem subquotient_basis {q : V → ℝ≥0} (h : UltrametricNormLaws w q)
    (f : V →ₗ[k] W) (hf : Function.Surjective f)
    (i : U →ₗ[k] W) (hi : Function.Injective i)
    (l : U →ₗ[k] Z) (hl : Function.Surjective l) :
    ∃ b : Basis (Fin (finrank k Z)) k Z,
      (∀ a z, f z = i a → coordSupNorm (realAbv w) b (l a) ≤ q z) ∧
      ∀ x, ∃ a z, f z = i a ∧ l a = x ∧ q z ≤ coordSupNorm (realAbv w) b x := by
  obtain ⟨r, hnorm, _, hle, hm⟩ := h.quotient_norm hc (fun x ↦ hr (q x)) f hf
  have hu : UltrametricNormLaws w (fun a ↦ r (i a)) := by
    refine ⟨fun a ha ↦ hnorm.pos _ (fun h ↦ ha (hi (h.trans (map_zero i).symm))), ?_, ?_⟩
    · intro c a
      rw [map_smul, hnorm.scalar]
    · intro a b
      rw [map_add]
      exact hnorm.add _ _
  obtain ⟨b, he, hb⟩ := hu.quotient_basis hc (fun a ↦ hr (r (i a))) l hl
  refine ⟨b, fun a z hz ↦ (he a).trans (hz ▸ hle z), fun x ↦ ?_⟩
  obtain ⟨a, ha, ha'⟩ := hb x
  obtain ⟨z, hz, hz'⟩ := hm (i a)
  exact ⟨a, z, hz, ha, hz'.le.trans ha'⟩

end Linear

variable {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {Word : C → Prop} {s : WordMoves Word}
  {G J X Y A : C} (t : WordCoordinates s p w) (o : Outer Word)
  (hg : Word G) (u : G ⟶ J) [Epi u]

namespace Outer

theorem incl_mono [IsSplitMono o.u] [IsSplitMono o.v] (X : C) : Mono (o.incl X) := by
  apply (IsSplitMono.mk' ⟨retraction o.u ⊗ₘ (𝟙 X ⊗ₘ retraction o.v), ?_⟩).mono
  rw [incl, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, IsSplitMono.id,
    IsSplitMono.id, Category.id_comp, id_tensorHom_id, id_tensorHom_id]

theorem quot_split [IsSplitEpi o.a] [IsSplitEpi o.b] (X : C) : IsSplitEpi (o.quot X) := by
  refine IsSplitEpi.mk' ⟨section_ o.a ⊗ₘ (𝟙 X ⊗ₘ section_ o.b), ?_⟩
  rw [quot, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, IsSplitEpi.id,
    IsSplitEpi.id, Category.id_comp, id_tensorHom_id, id_tensorHom_id]

end Outer

namespace WordCoordinates

include hg in
theorem outer_norm [IsSplitMono o.u] [IsSplitMono o.v] (hx : Word X) :
    UltrametricNormLaws w (fun z : J ⟶ o.S ⊗ (X ⊗ o.T) ↦ t.norm.size (u ≫ z ≫ o.incl X)) := by
  have hy := s.tensor o.hu (s.tensor hx o.hv)
  let : Mono (o.incl X) := o.incl_mono X
  constructor
  · intro z hz
    apply t.norm.pos hg hy
    intro h
    apply hz
    apply (cancel_mono (o.incl X)).mp
    apply (cancel_epi u).mp
    simpa using h
  · intro c z
    rw [Linear.smul_comp, Linear.comp_smul, t.norm_scalar hg hy]
  · intro z z'
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact t.norm.add_le hg hy _ _

private theorem lift_onto (f : X ⟶ Y) [IsSplitEpi f] :
    Function.Surjective (Linear.rightComp k J f) :=
  fun x ↦ ⟨x ≫ section_ f, by rw [Linear.rightComp_apply, Category.assoc, IsSplitEpi.id,
    Category.comp_id]⟩

variable [IsSplitMono o.u] [IsSplitMono o.v] [IsSplitEpi o.a] [IsSplitEpi o.b]
include hc hr hg

/-- Bottom endpoint. Every representative in the outer subobject gives
an upper bound on the norm in the quotient. -/
theorem bottom_basis (hy : Word Y) :
    ∃ b : Basis (Fin (finrank k (J ⟶ o.L ⊗ (Y ⊗ o.R)))) k (J ⟶ o.L ⊗ (Y ⊗ o.R)),
    (∀ x z, z ≫ o.quot Y = x → coordSupNorm (realAbv w) b x ≤ t.norm.size (u ≫ z ≫ o.incl Y)) ∧
      ∀ x, ∃ z, z ≫ o.quot Y = x ∧ t.norm.size (u ≫ z ≫ o.incl Y) ≤ coordSupNorm (realAbv w) b x := by
  let : IsSplitEpi (o.quot Y) := o.quot_split Y
  obtain ⟨b, he, hb⟩ := (t.outer_norm o hg u hy).quotient_basis hc (fun _ ↦ hr _)
    (Linear.rightComp k J (o.quot Y)) (lift_onto _)
  refine ⟨b, ?_, hb⟩
  rintro _ z rfl
  exact he z

/-- Top endpoint, with the exact order of the three induced norms. -/
theorem top_basis (hx : Word X) (i : A ⟶ X) (l : A ⟶ Y) [IsSplitMono i] [IsSplitEpi l] :
    ∃ b : Basis (Fin (finrank k (J ⟶ o.L ⊗ (Y ⊗ o.R)))) k (J ⟶ o.L ⊗ (Y ⊗ o.R)),
    (∀ (a : J ⟶ o.L ⊗ (A ⊗ o.R)) z, z ≫ o.quot X = a ≫ o.L ◁ (i ▷ o.R) →
      coordSupNorm (realAbv w) b (a ≫ o.L ◁ (l ▷ o.R)) ≤ t.norm.size (u ≫ z ≫ o.incl X)) ∧
    ∀ x, ∃ (a : J ⟶ o.L ⊗ (A ⊗ o.R)) (z : J ⟶ o.S ⊗ (X ⊗ o.T)),
      z ≫ o.quot X = a ≫ o.L ◁ (i ▷ o.R) ∧ a ≫ o.L ◁ (l ▷ o.R) = x ∧
      t.norm.size (u ≫ z ≫ o.incl X) ≤ coordSupNorm (realAbv w) b x := by
  let : IsSplitEpi (o.quot X) := o.quot_split X
  let : Mono (o.L ◁ (i ▷ o.R)) := (IsSplitMono.mk' ⟨o.L ◁ (retraction i ▷ o.R), by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, IsSplitMono.id, id_whiskerRight,
      whiskerLeft_id]⟩).mono
  let : IsSplitEpi (o.L ◁ (l ▷ o.R)) := IsSplitEpi.mk' ⟨o.L ◁ (section_ l ▷ o.R), by
    rw [← whiskerLeft_comp, ← comp_whiskerRight, IsSplitEpi.id, id_whiskerRight,
      whiskerLeft_id]⟩
  obtain ⟨b, he, hb⟩ := subquotient_basis hc hr (t.outer_norm o hg u hx)
    (Linear.rightComp k J (o.quot X)) (lift_onto _)
    (Linear.rightComp k J (o.L ◁ (i ▷ o.R))) (fun _ _ h ↦ (cancel_mono _).mp h)
    (Linear.rightComp k J (o.L ◁ (l ▷ o.R))) (lift_onto _)
  exact ⟨b, he, hb⟩

end WordCoordinates
end CatLib.Frobenius
