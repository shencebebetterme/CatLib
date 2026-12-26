/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:29:15 +08:00
-/
module

public import CatLib.QuantumTopology.Presemisimple
public import CatLib.TwoCategory.Generator
public import CatLib.TwoCategory.Condensation.Splitting
public import CatLib.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory

/-! # Finite semisimple 2-categories and splitting separable monads

The classification theorem requires binary direct sums and unital
separable monad splittings. CatLib gives finite sum diagrams and splittings
of nonunital 2-condensation monads. Recover the unit after splitting.
-/

public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : Type*} [Bicategory B]

/-- The two definitions put the section and the two module laws in
different orders. -/
theorem separableMonad_iff {X : B} (p : X ⟶ X) [MonObj p] :
    IsSeparableMonad p ↔ IsSeparableAlgebraObject p :=
  ⟨fun ⟨d,l,r,h⟩ => ⟨d,⟨l,r⟩,h⟩, fun ⟨d,⟨l,r⟩,h⟩ => ⟨d,l,r,h⟩⟩

/-- Unital separable monads split by the original condensation, with
a section of the counit. -/
theorem IsCondensationComplete.separableMonadsSplit (h : IsCondensationComplete B) :
    SeparableMonadsSplit B := by
  intro X p m hp
  obtain ⟨s⟩ := (h.separable_iff_splits p).mp ((separableMonad_iff p).mp hp)
  refine ⟨s.target,s.f,s.g,
    ⟨s.adj.toAdjunction,s.iso,s.unit,?_⟩,⟨⟨s.adj.section_,s.adj.section_counit⟩⟩⟩
  refine Eq.trans ?_ s.mul
  dsimp only [SeparableAdjunction.toCondensation, Condensation.mul]
  bicategory

variable [∀ X Y : B, Abelian (X ⟶ Y)]

theorem HasFiniteSums.hasFiniteDirectSums [LocallyAdditive B] (s : HasFiniteSums B) :
    HasFiniteDirectSums B := by
  let := LocallyAdditive.toIsLocallyAdditive (B := B)
  refine ⟨?_, ?_⟩
  · obtain ⟨Z,⟨p⟩⟩ := s 0 Fin.elim0
    refine ⟨Z,(IsZero.iff_id_eq_zero _).mpr ?_⟩
    simpa using (p.resolution_total (𝟙 Z)).symm
  intro X Y
  let D : Fin 2 → B := ![X,Y]
  obtain ⟨P,⟨p⟩⟩ := s 2 D
  obtain ⟨i,r,d,o,c,⟨h⟩,e⟩ := p.isDirectSum
  let b : BinaryBicone (r 0 ≫ i 0) (r 1 ≫ i 1) := {
    pt := c.pt
    fst := c.π 0
    snd := c.π 1
    inl := c.ι 0
    inr := c.ι 1
    inl_fst := by simp
    inl_snd := by simp
    inr_fst := by simp
    inr_snd := by simp }
  exact ⟨⟨P,i 0,i 1,r 0,r 1,(d 0).some,(d 1).some,o 0 1 (by decide),o 1 0 (by decide),
    b,isBinaryBilimitOfTotal b (by simpa only [Fin.sum_univ_two] using IsBilimit.total h),e.some⟩⟩

variable (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]

theorem LocallyFiniteSemisimple.linearSemisimple [LocallyFiniteSemisimple k B]
    (X Y : B) : Linear.IsFiniteSemisimple k (X ⟶ Y) := by
  classical
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  let := SimpleClass.fintype k (X ⟶ Y)
  have h := LocallyFiniteSemisimple.homSemisimple k X Y
  exact ⟨h.toIsSemisimpleCategory,h.finiteDimensional_hom,
    Finset.univ.image SimpleClass.rep,fun f hf => ⟨(SimpleClass.of f).rep,
      Finset.mem_image_of_mem _ (Finset.mem_univ _),⟨(SimpleClass.repOfIso f).symm⟩⟩⟩

/-- The original finite list of simple objects covers all equivalence
classes. No choice of a skeleton of the 2-category is needed. -/
theorem FiniteSemisimple.isFiniteSemisimpleTwoCategory [FiniteSemisimple k B] :
    letI := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
    IsFiniteSemisimpleTwoCategory B k := by
  let := LocallyFiniteSemisimple.bicategoryLocallyLinear k (B := B)
  have c := FiniteSemisimple.complete (k := k) (B := B)
  refine ⟨LocallyFiniteSemisimple.linearSemisimple k,fun f => TwoCategory.HasAdjoints.both f,
    c.1.hasFiniteDirectSums,IsCondensationComplete.separableMonadsSplit c.2,?_⟩
  obtain ⟨n,D,hD,cov⟩ := FiniteSemisimple.finiteSimples (k := k) (B := B)
  refine Finite.of_surjective (fun i : Fin n => Quot.mk _ ⟨D i,hD i⟩) ?_
  intro q
  induction q using Quot.inductionOn with
  | _ X =>
    obtain ⟨i,e⟩ := cov X.1 X.2
    exact ⟨i,Quot.sound e⟩

end CatLib.TwoCategory
