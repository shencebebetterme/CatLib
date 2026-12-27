/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:29:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.CoherentTransport
public import CatLib.FusionCategory.Morita.PicardSections
public import CatLib.FusionCategory.Morita.RegularComparison
public import CatLib.FusionCategory.Morita.TripleComparison

/-! # Coherent transport for the Picard groupoid

Transport to the center preserves the positive section. On the negative
section the boundary equivalence compensates the transport. These facts
normalize the unit and product comparisons simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalLeftAction
open FiniteSemisimpleBimoduleCategory

universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (max z u)) [Category.{u} C] [BraidedFusionCategory k C]

local notation "P" => Center.ofBraided C
local notation "R" => reverseBraided (A := C)
local notation "I" => regularRepresentative k C
local notation "D" => BraidedAut.trivial (PicardModule k C) k C

/-- The identification with the positive section cancels the central
crossing objectwise. -/
def NormalizedPositive
    (p : BraidedAut.SectionIso (transportFunctor.{u,z} k C) P D) : Prop :=
  ∀ (M : PicardModule k C) X (m : M.fusionBimodule.carrier),
    (M.translation.iso ((P).obj X) m).hom ≫ ((p.iso M).hom.app X).f ⊵ₗ m = 𝟙 _

theorem exists_normalizedPositiveSection :
    ∃ p : BraidedAut.SectionIso (transportFunctor.{u,z} k C) P D,
      NormalizedPositive.{u,z} k C p := by
  choose t h hn using fun M : PicardModule k C => exists_normalizedPositive.{u,z} M
  refine ⟨⟨fun M => ((P) ⋙ M.centralTransport).leftUnitor ≪≫ t M, ?_, ?_⟩, ?_⟩
  · intro M
    exact inferInstanceAs (NatTrans.IsMonoidal (((P) ⋙ M.centralTransport).leftUnitor.hom ≫ (t M).hom))
  · intro M N f X
    change ((transportFunctor.{u,z} k C).map f).app ((P).obj X) ≫ N.centralTransport.map ((P).map (𝟙 X)) ≫
      𝟙 _ ≫ (t N).hom.app X = 𝟙 _ ≫ (t M).hom.app X
    erw [CategoryTheory.Functor.map_id,
      Category.id_comp, Category.id_comp, Category.id_comp]
    exact normalizedPositive_natural.{u,z} t hn f X
  · intro M X m
    change _ ≫ (𝟙 _ ≫ (t M).hom.app X).f ⊵ₗ m = _
    rw [Category.id_comp]
    exact hn M X m

/-- The positive section has trivial compensating action. -/
theorem positiveSection :
    Nonempty (BraidedAut.SectionIso (transportFunctor.{u,z} k C) P D) :=
  ⟨(exists_normalizedPositiveSection.{u,z} k C).choose⟩

/-- An initial identification of regular transport with the identity. -/
theorem regular_transport :
    ∃ a : ((transportFunctor.{u,z} k C)).obj I ≅ 𝟭 (Center C), a.hom.IsMonoidal := by
  let : (FiniteSemisimpleBimoduleCategory.regular k C).rightActionDual.IsEquivalence :=
    regular_hasInverse.rightActionDual_isEquivalence
  obtain ⟨a,h,_⟩ := (I).translation.exists_changeIso_of_equivalence
    (N := FiniteSemisimpleBimoduleCategory.regular k C) (G := 𝟭 (Center C))
    (CentralTranslationComparison.regularIdentity C) (regularRepresentative_equivalence k C)
  exact ⟨a, h⟩

variable (nd : IsMugerNondegenerate C)
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)

/-- Choose coherent comparisons together with their positive and negative
section identifications, so that tensorators can be evaluated on both. -/
theorem exists_coherentTransport :
    letI := monoidal k C nd
    letI := boundaryMonoidal k C nd
    ∃ S : CoherentTransport (transportFunctor.{u,z} k C),
      (∃ p : BraidedAut.SectionIso (transportFunctor.{u,z} k C) P D,
        S.Matches p ∧ NormalizedPositive.{u,z} k C p) ∧
      (∃ n : BraidedAut.SectionIso (transportFunctor.{u,z} k C) R E, S.Matches n) := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  obtain ⟨p,hp₀⟩ := exists_normalizedPositiveSection.{u,z} k C
  obtain ⟨s, hs, hn⟩ := exists_negativeSection.{u,z} k C nd
  let n : BraidedAut.SectionIso (transportFunctor.{u,z} k C) R E := ⟨s, hs, hn⟩
  obtain ⟨a, ha⟩ := regular_transport.{u,z} k C
  obtain ⟨S,hp,hn⟩ := FusionCenter.exists_coherentTransport (transportFunctor.{u,z} k C) nd p n
    (fun M N => productComparison.{u,z} M N) a
  exact ⟨S,⟨p,hp,hp₀⟩,⟨n,hn⟩⟩

/-- On a nondegenerate category the center transport of Picard modules
admits unit and multiplication comparisons satisfying all four diagrams. -/
theorem nonempty_coherentTransport :
    let := monoidal k C nd
    Nonempty (CoherentTransport (transportFunctor.{u,z} k C)) :=
  ⟨(exists_coherentTransport.{u,z} k C nd).choose⟩

end CatLib.PicardModule
