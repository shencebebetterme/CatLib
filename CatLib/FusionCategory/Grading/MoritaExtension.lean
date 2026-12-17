/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:24:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.BimoduleNeutral
public import CatLib.FusionCategory.MoritaAlgebraPresentation
public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation

/-! # Graded extensions of a categorical Morita partner

EGNO Lemma 9.8.3. Reconstruct the neutral Morita partner using an internal
endomorphism algebra, include the algebra into the graded category, and
take bimodules there. The tensor product on the new category is balanced
over that same algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] neutralFusionCategory
set_option backward.isDefEq.respectTransparency false

universe u v w t
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G)
    {D : Type*} [Category* D] [FusionCategory k D]

/-- EGNO Lemma 9.8.3. If C is faithfully graded by G and D is categorically
Morita equivalent to its neutral component, some Morita partner of C has a
faithful G-grading with neutral component linearly tensor equivalent to D. -/
theorem exists_morita_extension (faithful : γ.IsFaithful)
    (mor : AreCategoricallyMoritaEquivalent.{t,v} k (γ.Component 1) D) :
    ∃ B : FusionModel.{max u v,v,w} k,
      AreCategoricallyMoritaEquivalent.{max u v,v} k C B.carrier ∧
      letI := SimpleClass.fintype k B.carrier
      ∃ δ : FusionGrading k B.carrier G, δ.IsFaithful ∧
        ∃ e : D ≌ δ.Component 1, Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  obtain ⟨A, sep, connected, ⟨p⟩⟩ := mor.exists_connected_presentation
  let P := γ.component k C 1
  let L := P.ι.mapMon.obj A
  have sepL : IsSeparableAlgebraObject L.X := sep.map P.ι A.X
  have dim : Module.finrank k (𝟙_ C ⟶ L.X) = 1 :=
    (tensorUnitHomEquiv (k := k) P.ι P.fullyFaithfulι A.X).finrank_eq.symm.trans connected
  let := connectedBimoduleFusion k A sep connected
  let := connectedBimoduleFusion k L sepL dim
  let := (connectedBimoduleFusion k L sepL dim).rigid
  let := (connectedBimoduleFusion k L sepL dim).monoidalPreadditive
  let := SimpleClass.fintype k (Bimod L L)
  obtain ⟨⟨q⟩, ⟨r⟩, δ, surj, _, E, ⟨mon⟩, lin⟩ :=
    γ.exists_connected_bimodule_extension A sep connected faithful
  obtain ⟨F, linear, ⟨tensor⟩⟩ := p.equivalentPartner q
  let B : FusionModel.{max u v,v,w} k :=
    { carrier := Bimod L L, fusion := connectedBimoduleFusion k L sepL dim }
  have dual : AreCategoricallyMoritaEquivalent.{max u v,v} k C (Bimod L L) :=
    ⟨RightModules L.X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, RightModules.exactAction_of_separable k L.X sepL, ⟨r⟩⟩
  exact ⟨B, dual, δ, surj, F.trans E,
    ⟨inferInstanceAs (F.functor ⋙ E.functor).Monoidal⟩,
    inferInstanceAs ((F.functor ⋙ E.functor).Linear k)⟩

end CatLib.FusionGrading
