/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:11:12 +08:00
-/
module

public import CatLib.TwoCategory.Local.Boundary
public import CatLib.TwoCategory.Modules.Decomposition

/-! # Internal sums and simple decompositions of local modules in 2Vect

The comparison with braided module categories identifies all hom
categories definitionally. Object round trips are equivalences, so we
change the apex of an external sum or its summands before lifting it.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
universe u

namespace DirectSum
variable {B : Type*} [Bicategory B] [∀ X Y : B, Preadditive (X ⟶ Y)] [LocallyAdditive B]
  {ι : Type*} {D E : ι → B} {M : B}

/-- Replace each summand by an equivalent object, leaving the apex fixed. -/
def changeSummands (p : DirectSum D M) (e : ∀ i, Bicategory.Equivalence (D i) (E i)) :
    DirectSum E M where
  π i := p.π i ≫ (e i).hom
  ι₀ i := (e i).inv ≫ p.ι₀ i
  universal Z := by
    let := p.universal Z
    let A := CategoryTheory.Equivalence.pi fun i => postcompEquivalence (e i) Z
    have t : project p.π Z ⋙ A.functor ≅
        project (D := E) (fun i => p.π i ≫ (e i).hom) Z :=
      NatIso.pi' (fun i => associatorNatIsoLeft Z (p.π i) (e i).hom)
    exact Functor.isEquivalence_of_iso t
  couniversal Z := by
    let := p.couniversal Z
    let A := CategoryTheory.Equivalence.pi fun i => precompInvEquivalence (e i) Z
    have t : restrict p.ι₀ Z ⋙ A.functor ≅
        restrict (D := E) (fun i => (e i).inv ≫ p.ι₀ i) Z :=
      NatIso.pi' (fun i => (associatorNatIsoRight (e i).inv (p.ι₀ i) Z).symm)
    exact Functor.isEquivalence_of_iso t
  diagonal i :=
    (α_ _ _ _) ≪≫ ((e i).inv ◁ᵢ ((α_ _ _ _).symm ≪≫
      p.diagonal i ▷ᵢ (e i).hom ≪≫ λ_ _)) ≪≫ (e i).counit
  offDiagonal i j h := by
    have z : IsZero ((p.ι₀ i ≫ p.π j) ≫ (e j).hom) :=
      (postcomp (D i) (e j).hom).map_isZero (p.offDiagonal i j h)
    have y : IsZero (p.ι₀ i ≫ p.π j ≫ (e j).hom) := z.of_iso (α_ _ _ _).symm
    exact ((precomp (E j) (e i).inv).map_isZero y).of_iso (α_ _ _ _)

end DirectSum

namespace TwoVect.LocalModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [RigidCategory A.carrier]
  [MonoidalPreadditive A.carrier] [IsMultifusionCategory k A.carrier] [BraidedCategory A.carrier]
  {ι : Type*} {D : ι → LocalModule A} {M : LocalModule A}

local instance multifusion : MultifusionCategory k A.carrier := MultifusionCategory.ofExisting k _

/-- The comparison identifies both universal functors and the matrix equations. -/
def ofExternalSum (p : DirectSum (fun i => (D i).external) M.external) : DirectSum D M where
  π := p.π
  ι₀ := p.ι₀
  universal Z := p.universal Z.external
  couniversal Z := p.couniversal Z.external
  diagonal := p.diagonal
  offDiagonal := p.offDiagonal

/-- Internalize the sum object, transporting the projections and inclusions
by the equivalence comparing the two external module structures. -/
def internalSum {N : BraidedModCat.{u,u+1} k A.carrier}
    (p : DirectSum (fun i => (D i).external) N) :
    DirectSum D (internalize N) :=
  ofExternalSum (p.transport (externalInternalize N))

/-- Every finite tuple has a sum in internal local modules. -/
theorem hasFiniteSums : HasFiniteSums (LocalModule A) := by
  intro n F
  obtain ⟨N,⟨p⟩⟩ := BraidedModCat.finiteSums (k := k) n (fun i => (F i).external)
  exact ⟨_, ⟨internalSum (D := F) p⟩⟩

/-- Internalize all summands of a prescribed external decomposition. -/
def internalDecomposition {E : ι → BraidedModCat.{u,u+1} k A.carrier}
    (p : DirectSum E M.external) : DirectSum (fun i => internalize (E i)) M :=
  ofExternalSum (p.changeSummands (fun i => reverse (externalInternalize (E i))))

/-- Simple decompositions in the bicategory with holonomy on the Deligne action. -/
theorem hasSimpleDecompositions : HasSimpleDecompositions (LocalModule A) := by
  intro N
  obtain ⟨n,E,s,⟨p⟩⟩ :=
    BraidedModCat.hasSimpleDecompositions ModCat.hasSimpleDecompositions N.external
  refine ⟨n, fun i => internalize (E i), fun i => ?_, ⟨internalDecomposition p⟩⟩
  exact (simpleObject_iff_of_equivalence (externalInternalize (E i))).mpr (s i)

/-- Equivalences on externalizations are equivalences on the internal objects. -/
def ofExternalEquivalence {N : LocalModule A} (d : Bicategory.Equivalence M.external N.external) :
    Bicategory.Equivalence M N :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := (show M ⟶ N from d.hom))
    (g := (show N ⟶ M from d.inv)) d.unit d.counit

/-- Finiteness of the essential set of simple objects is the same on both sides. -/
theorem finiteSimpleObjects_iff :
    FiniteSimpleObjects (LocalModule A) ↔
      FiniteSimpleObjects (BraidedModCat.{u,u+1} k A.carrier) := by
  constructor
  · rintro ⟨n,F,h,s⟩
    refine ⟨n, fun i => (F i).external, h, fun N hN => ?_⟩
    let d := externalInternalize (A := A) N
    obtain ⟨i,⟨q⟩⟩ := s (internalize N) ((simpleObject_iff_of_equivalence d).mpr hN)
    exact ⟨i, ⟨chain (mapEquivalence (restrict A).toPseudofunctor q) d⟩⟩
  · rintro ⟨n,F,h,s⟩
    refine ⟨n, fun i => internalize (F i), fun i => ?_, fun N hN => ?_⟩
    · exact (simpleObject_iff_of_equivalence (externalInternalize (F i))).mpr (h i)
    · obtain ⟨i,⟨q⟩⟩ := s N.external hN
      exact ⟨i, ⟨ofExternalEquivalence (chain (externalInternalize (F i)) q)⟩⟩

end TwoVect.LocalModule
end CatLib.TwoCategory
