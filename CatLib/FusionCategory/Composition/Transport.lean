/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:08:43 +08:00
-/
module

public import CatLib.FusionCategory.Composition.LocalBaseChange
public import CatLib.FusionCategory.Composition.Regular
public import CatLib.FusionCategory.Composition.Complement

/-! # Transporting a Tannakian reduction by braided equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open Tannaka FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
variable {X Y : Witt.Model k} {L : Type u} [Group L] [Fintype L]
attribute [local instance] nonzero

variable (j : LinearBraidedEmbedding k (FDRep k G) X.C) (i : LinearBraidedEmbedding k (FDRep k L) X.C)

open Deequivariantization LocalModules
set_option synthInstance.maxSize 4096

open RightModules GaloisAlgebra
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def cond (Z : Witt.Model k) (A : Mon Z.C) (a : IsConnectedEtaleAlgebraObject k A.X) :
    Witt.Model k := Z.condense A.X a

def changeEquivalence (A : Mon X.C) (B : Mon Y.C)
    (a : IsConnectedEtaleAlgebraObject k A.X) (b : IsConnectedEtaleAlgebraObject k B.X)
    (E : LinearBraidedEquivalence k X.C Y.C) (r : B ≅ E.equiv.functor.mapMon.obj A) :
    LinearBraidedEquivalence k (cond X A a).C (cond Y B b).C := by
  let := a.1.1
  let := b.1.1
  let := LocalModules.braidedFusion k A.X a
  let := (LocalModules.braidedFusion k A.X a).rigid
  let := LocalModules.braidedFusion k B.X b
  let := (LocalModules.braidedFusion k B.X b).rigid
  let := braidedCentralMonObj A
  let := braidedCentralMonObj B
  let F := E.equiv.functor
  let e := braidedBaseChange r
  let J := LocalModules.change e
  let br : J.Braided := changeBraided e
  let add : J.Additive := ⟨fun {_ _ f g} => ObjectProperty.hom_ext _
    (Monad.Algebra.Hom.ext (F.map_add (f := f.hom.f) (g := g.hom.f)))⟩
  let lin : J.Linear k := ⟨fun f c => ObjectProperty.hom_ext _
    (Monad.Algebra.Hom.ext (F.map_smul c f.hom.f))⟩
  have d : fusionFPDim k B.X = fusionFPDim k A.X :=
    (fusionFPDim_iso k ((Mon.forget _).mapIso r)).trans
      (fusionFPDim_map k F (fun V W => (Functor.Monoidal.μIso F V W).symm)
        (Functor.Monoidal.εIso F).symm _)
  let : J.IsEquivalence := FusionImage.isEquivalence_of_globalFPDim k J (change_ff e)
    (by rw [LocalModules.globalFPDim k _ a X.nd,LocalModules.globalFPDim k _ b Y.nd,
      fusionGlobalFPDim_equivalence k E.equiv,d])
  exact { equiv := J.asEquivalence, braided := br, additive := add, linear := lin }

def post (E : LinearBraidedEquivalence k X.C Y.C) :
    LinearBraidedEmbedding k (FDRep k G) Y.C :=
  { F := j.F ⋙ E.equiv.functor, ff := j.ff.comp E.equiv.fullyFaithfulFunctor }

def transport (E : LinearBraidedEquivalence k X.C Y.C) :
    LinearBraidedEquivalence k (reduce j).C (reduce (post j E)).C :=
  changeEquivalence (X := X) (Y := Y) _ _ (etale j) (etale (post j E)) E
    ((Functor.mapMonCompIso (F := j.F) (G := E.equiv.functor)).app (functionAlgebra k G))

def isoChange (A B : Mon X.C)
    (a : IsConnectedEtaleAlgebraObject k A.X) (b : IsConnectedEtaleAlgebraObject k B.X)
    (r : B ≅ A) :
    LinearBraidedEquivalence k (cond X A a).C (cond X B b).C :=
  changeEquivalence (X := X) (Y := X) A B a b .refl (r ≪≫ Functor.mapMonIdIso.symm.app A)

def same (eq : image j = image i) : LinearBraidedEquivalence k (reduce j).C (reduce i).C := by
  let := SimpleClass.fintype k X.C
  have h := image_mem i (functionAlgebra k L).X
  rw [← eq] at h
  let e := (same_group j i eq).some
  let r := (regular_iso j (algebra i.F) (etale i) ((FusionImage.property k j.F j.ff _).mp h)
    (by rw [regular_dim,Nat.card_congr e.toEquiv])).some
  exact isoChange (X := X) _ _ (etale j) (etale i) r

end CatLib.FusionSeries
