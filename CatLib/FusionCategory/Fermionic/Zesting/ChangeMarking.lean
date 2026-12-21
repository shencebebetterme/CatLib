/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:02:23 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.PushBraided
public import CatLib.FusionCategory.Fermionic.Zesting.Minimal
public import CatLib.FusionCategory.MarkedEquivalence

/-! # The square on the marked subcategory under change of model -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {X : Witt.Model ℂ} (i : LinearBraidedEmbedding ℂ B.C X.C)
variable {Y : Witt.Model ℂ} (j : LinearBraidedEmbedding ℂ B.C Y.C)
    (e : LinearBraidedEquivalence ℂ X.C Y.C) (a : i.F ⋙ e.equiv.functor ≅ j.F)
    [a.hom.IsMonoidal]
open Functor.LaxMonoidal
local notation "I₀" => liftEven (isFermion i) i (neutral i)
local notation "J₀" => liftEven (isFermion j) j (neutral j)


def changeLine : fermion j ≅ e.equiv.functor.obj (fermion i) :=
  (a.app (B.base.F.obj (SVec.oddLine ℂ))).symm

local notation "P" => push (isFermion i) (isFermion j) (changeLine i j e a)

def comparisonEven : (I₀) ⋙ (P) ≅ (J₀) := NatIso.ofComponents
  (fun V => Piece.iso (a.app V)) (fun u => Piece.ext (a.hom.naturality u))

instance : (comparisonEven i j e a).hom.IsMonoidal where
  unit := Piece.ext (NatTrans.IsMonoidal.unit (τ := a.hom))
  tensor V W := by
    apply Piece.ext
    rw [Piece.hom_comp,Piece.hom_comp]
    erw [Piece.on]
    have h := NatTrans.IsMonoidal.tensor (τ := a.hom) V W
    let J := e.equiv.functor
    change (μ J (i.F.obj V) (i.F.obj W) ≫ J.map (μ i.F V W)) ≫ a.hom.app _ =
      (a.hom.app V ⊗ₘ a.hom.app W) ≫ μ j.F _ _ at h
    rw [← Category.id_comp (μ J (i.F.obj V) (i.F.obj W)),← id_tensorHom_id] at h
    exact h

def sourceGenerators : TensorGenerators ℂ (Piece (isFermion i)) (model i).C where
  functor := includePiece (isFermion i) X.nd
  ff := Functor.FullyFaithful.ofFullyFaithful _
  generate W := by
    obtain ⟨n,v,⟨α⟩⟩ := exists_rep_decomposition ℂ W
    let L := labels (isFermion i) X.nd
    refine ⟨n,fun r => label (isFermion i) (L.symm (v r)),⟨biproduct.mapIso ?_ ≪≫ α.symm⟩⟩
    exact fun r => (repIso (isFermion i) X.nd _).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (L.apply_symm_apply (v r)))

def targetGenerators : TensorGenerators ℂ (Piece (isFermion i)) (model j).C where
  functor := (P) ⋙ (sourceGenerators j).functor
  ff := (pushFF _ _ _ e.equiv.fullyFaithfulFunctor).comp (sourceGenerators j).ff
  generate W := by
    obtain ⟨n,v,⟨u⟩⟩ := (sourceGenerators j).generate W
    exact ⟨n,fun r => (P).objPreimage (v r),⟨biproduct.mapIso (fun r =>
      (sourceGenerators j).functor.mapIso ((P).objObjPreimageIso (v r))) ≪≫ u⟩⟩

def comparisonMarking : (I₀) ⋙ (targetGenerators i j e a).functor ≅ (marking j).F :=
  (Functor.associator (I₀) (P) (sourceGenerators j).functor).symm ≪≫
    Functor.isoWhiskerRight (comparisonEven i j e a) (sourceGenerators j).functor

instance : (comparisonMarking i j e a).hom.IsMonoidal :=
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator (I₀) (P) (sourceGenerators j).functor).inv ≫
    Functor.whiskerRight (comparisonEven i j e a).hom (sourceGenerators j).functor))

theorem respects_marking (h : i.Over j) : (marking i).Over (marking j) := by
  obtain ⟨e,a,ha⟩ := h
  let t := changeLine i j e a
  let Q := push (isFermion i) (isFermion j) t
  let R := includePiece (isFermion j) Y.nd
  let v : (I₀) ⋙ (sourceGenerators i).functor ≅ (marking i).F := Iso.refl _
  let : v.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 (marking i).F))
  exact LinearBraidedEmbedding.Over.generators (sourceGenerators i) (targetGenerators i j e a)
    (fun U V => Functor.LaxBraided.braided (F := includePiece (isFermion i) X.nd) U V)
    (fun U V => Functor.LaxBraided.braided (F := Q ⋙ R) U V)
    (I₀) v (comparisonMarking i j e a)

end CatLib.Fermionic.Zest