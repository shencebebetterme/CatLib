/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:19:09 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.BraidedLift
public import CatLib.FusionCategory.Witt.Lagrangian

/-! # Uniqueness of the braided product

Complementary embeddings `X ⥤ Z` and `Y ⥤ Z` give an equivalence `X ⊠ Y ≃ Z` with the
componentwise braided structure on the matrix model. This also compares any two
realizations and allows braided equivalences in each variable separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct FusionImage
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X X' Y Y' Z Z' : Model k}

/-- On simple pairs this sends `(i,j)` to `F(i) ⊗ G(j)`. The equivalence uses the
original monoidal structures on the source and target. -/
def Product.equivalence (p : Product X Y Z) :
    LinearBraidedEquivalence k (X.tensor Y).C Z.C :=
  FusionImage.braidedEquivalence k p.F p.G p.ff p.gg p.centralizer X.nd

/-- Comparison of two decompositions with the same factors. -/
def Product.compare (p : Product X Y Z) (q : Product X Y Z') :
    LinearBraidedEquivalence k Z.C Z'.C :=
  p.equivalence.symm.trans q.equivalence

/-- Changing either factor by a linear braided equivalence keeps the same ambient
category and the same two essential images. -/
def Product.precompose (p : Product X Y Z) (e : LinearBraidedEquivalence k X'.C X.C)
    (f : LinearBraidedEquivalence k Y'.C Y.C) : Product X' Y' Z where
  F := e.equiv.functor ⋙ p.F
  G := f.equiv.functor ⋙ p.G
  ff := e.equiv.fullyFaithfulFunctor.comp p.ff
  gg := f.equiv.fullyFaithfulFunctor.comp p.gg
  centralizer W := by
    constructor
    · rintro ⟨y,⟨i⟩⟩ x
      exact (p.centralizer W).mp ⟨f.equiv.functor.obj y,⟨i⟩⟩ (e.equiv.functor.obj x)
    · intro h
      have c (x : X.C) : Centralizes (p.F.obj x) W :=
        ((h (e.equiv.inverse.obj x)).symm.of_mono_right
          (p.F.map (e.equiv.counitIso.app x).inv)).symm
      obtain ⟨y,⟨i⟩⟩ := (p.centralizer W).mpr c
      exact ⟨f.equiv.inverse.obj y,⟨p.G.mapIso (f.equiv.counitIso.app y) ≪≫ i⟩⟩

/-- Deligne product respects linear braided equivalences of both inputs. -/
def tensorCongr (e : LinearBraidedEquivalence k X.C X'.C)
    (f : LinearBraidedEquivalence k Y.C Y'.C) :
    LinearBraidedEquivalence k (X.tensor Y).C (X'.tensor Y').C :=
  ((X'.tensorProduct Y').precompose e f).equivalence

omit [CharZero k] in
/-- Lagrangian algebras transport along linear braided equivalences. -/
theorem HasLagrangian.map (h : HasLagrangian X) (e : LinearBraidedEquivalence k X.C Y.C) :
    HasLagrangian Y := by
  obtain ⟨L,lag⟩ := h
  exact ⟨e.equiv.functor.mapMon.obj L,lag.map e.equiv⟩

omit [CharZero k] in
theorem hasLagrangian_congr (e : LinearBraidedEquivalence k X.C Y.C) :
    HasLagrangian X ↔ HasLagrangian Y :=
  ⟨fun h => h.map e,fun h => h.map e.symm⟩

/-- A braided equivalence of ambient categories carries complementary embeddings
to complementary embeddings. -/
def Product.postcompose (p : Product X Y Z) (e : LinearBraidedEquivalence k Z.C Z'.C) :
    Product X Y Z' where
  F := p.F ⋙ e.equiv.functor
  G := p.G ⋙ e.equiv.functor
  ff := p.ff.comp e.equiv.fullyFaithfulFunctor
  gg := p.gg.comp e.equiv.fullyFaithfulFunctor
  centralizer W := by
    constructor
    · rintro ⟨y,⟨i⟩⟩ x
      have h := (p.centralizer _).mp (p.G.obj_mem_essImage y) x
      exact ((centralizes_map_iff e.equiv.functor _ _).mpr h).of_mono_right i.inv
    · intro h
      let A := e.equiv.inverse.obj W
      let i : e.equiv.functor.obj A ≅ W := e.equiv.counitIso.app W
      have c (x : X.C) : Centralizes (p.F.obj x) A :=
        (centralizes_map_iff e.equiv.functor _ _).mp ((h x).of_mono_right i.hom)
      obtain ⟨y,⟨j⟩⟩ := (p.centralizer _).mpr c
      exact ⟨y,⟨e.equiv.functor.mapIso j ≪≫ i⟩⟩

/-- The canonical algebra of `Z(B)` witnesses the Lagrangian property. -/
theorem center_hasLagrangian (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (B : Type (u+1)) [Category.{u} B] [FusionCategory k B] : HasLagrangian (center k B) := by
  let := FusionCategory.center k B
  exact ⟨FusionCenter.canonicalAlgebra k B, FusionCenter.canonicalAlgebra_lagrangian k B⟩

end CatLib.Witt
