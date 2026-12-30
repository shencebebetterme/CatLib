/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:45:31 +08:00
-/
module

public import CatLib.FusionCategory.BraidedQuotientCategory
public import CatLib.FusionCategory.GreatestTransparent
public import CatLib.TensorCategory.Condensation.AdjointAlgebra

/-! # Braided quotients and transparent connected étale algebras

The functor sending a quotient to its induced algebra is an equivalence
onto the full subcategory of transparent connected étale algebras. The
inverse on objects is given by free modules with their descended braiding.
Weak terminality means existence of comparison arrows, with no uniqueness
requirement.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorFunctor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

universe s d u v w s₀ d₀

/-- The full subcategory of connected étale algebras with transparent carrier. -/
def transparentAlgebras (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C] : ObjectProperty (Mon C) :=
  fun A => condensableAlgebras k C A ∧ ∀ X, Centralizes X A.X

namespace BraidedQuotient

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]

/-- Free modules present a braided quotient for every transparent connected
étale algebra. The epimorphic counit of the faithful forgetful functor
gives dominance. -/
def ofTransparent (A : Mon C) (ha : IsConnectedEtaleAlgebraObject k A.X)
    (tr : ∀ X, Centralizes X A.X) : BraidedQuotient.{max u v,v} k C := by
  let := ha.1.1
  let := RightModules.rigid k A.X ha.1.2
  let := RightModules.fusion k A.X ha
  let := RightModules.braidedOfTransparent A.X tr
  let := RightModules.freeBraidedOfTransparent A.X tr
  let T := rightModuleMonad A.X
  have : T.adj.IsMonoidal := RightModules.freeAdjunction_monoidal A.X
  exact {
    D := RightModules A.X
    F := T.free
    R := T.forget
    adj := T.adj
    dominant := fun M => ⟨T.forget.obj M,_,𝟙 _,T.adj.counit.app M,inferInstance,inferInstance⟩ }

/-- The algebra of this presentation is the specified algebra, including
its unit and multiplication. -/
def ofTransparentIso (A : Mon C) (ha : IsConnectedEtaleAlgebraObject k A.X)
    (tr : ∀ X, Centralizes X A.X) : (ofTransparent A ha tr).algebra ≅ A := by
  let := ha.1.1
  exact RightModules.forgetUnitAlgebraIso A.X

/-- Any prescribed pair of target universes can present a quotient,
provided that the field fits in the Hom universe. The induced algebra,
including the multiplication and unit, is unchanged up to isomorphism. -/
theorem exists_resized [Small.{d} k] (Q : BraidedQuotient.{s₀,d₀} k C) :
    ∃ T : BraidedQuotient.{s,d} k C, Nonempty (T.algebra ≅ Q.algebra) := by
  obtain ⟨B,cat,fus,⟨E⟩⟩ := BraidedFusionCategory.exists_model_of_small_field.{s,d} k Q.D
  let G := E.symm.equiv.functor
  let P := ofFunctor (k := k) (Q.F ⋙ G) (Q.dominant.comp_equivalence_iso (Iso.refl _))
  obtain ⟨i⟩ := (Q.dominant.equivalence_iff_induced_iso Q.adj P.dominant P.adj).mp
    ⟨E.symm, MonoidallyIsomorphic.refl _⟩
  exact ⟨P, ⟨i.symm⟩⟩

variable [IsAlgClosed k] [CharZero k]

/-- The algebra functor restricted to its essential image. -/
abbrev toTransparent (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    BraidedQuotient.{s,d} k C ⥤ (transparentAlgebras k C).FullSubcategory :=
  (transparentAlgebras k C).lift (induced k C)
    (fun Q => ⟨induced_condensable (k := k) Q.adj, induced_transparent Q.adj⟩)

instance [Small.{d} k] : (toTransparent.{s,d} k C).EssSurj where
  mem_essImage A := by
    obtain ⟨T,⟨i⟩⟩ := exists_resized.{s,d} (ofTransparent A.obj A.property.1 A.property.2)
    exact ⟨T,⟨(transparentAlgebras k C).isoMk (i ≪≫
      ofTransparentIso A.obj A.property.1 A.property.2)⟩⟩

instance [Small.{d} k] : (toTransparent.{s,d} k C).IsEquivalence where

/-- Dominant linear braided quotients with monoidal comparison triangles
modulo compatible natural isomorphisms form the category of transparent
connected étale algebras and their algebra homomorphisms. -/
def transparentEquivalence (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{d} k]
    (C : Type u) [Category.{v} C] [FusionCategory k C] [BraidedCategory C] :
    BraidedQuotient.{s,d} k C ≌ (transparentAlgebras k C).FullSubcategory :=
  (toTransparent k C).asEquivalence

omit [IsAlgClosed k] [CharZero k] in
/-- The weak terminality predicate agrees with weak terminality in the
category of triangles. -/
theorem weaklyTerminal_iff (Q : BraidedQuotient.{s,d} k C) :
    IsWeaklyTerminalBraidedQuotient k Q.F ↔ ∀ T, Nonempty (T ⟶ Q) := by
  constructor
  · intro h T
    obtain ⟨U,bu,au,lu,_,i,mi⟩ := h.factor T.dominant
    exact ⟨(show Triangle T Q from ⟨U,i⟩).hom⟩
  intro h
  refine ⟨Q.dominant,?_⟩
  intro B cat fus br F bf ad lin dom
  let := TensorCategory.small_field k Q.D
  let P := ofFunctor (k := k) F dom
  obtain ⟨T,⟨e⟩⟩ := exists_resized.{s,d} P
  obtain ⟨f⟩ := h T
  let t : Triangle P Q := Quotient.out ((homEquiv P Q).symm (e.inv ≫ (induced k C).map f))
  exact ⟨t.U,t.braided,t.additive,t.linear,t.i,t.monoidal⟩

end BraidedQuotient
end CatLib
