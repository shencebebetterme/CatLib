/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:06:54 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Functions
public import CatLib.FusionCategory.Composition.Reduction
public import CatLib.FusionCategory.LagrangianMorphisms

/-! # Uniqueness of the regular algebra inside a Tannakian subcategory -/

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

open MonObj BraidedCategory
open scoped CategoryTheory.Obj

omit [IsAlgClosed k] [CharZero k] [Fintype G] in
theorem reflect_comm (A : Mon (FDRep k G)) (B : Mon X.C) [IsCommMonObj B.X]
    (e : j.F.mapMon.obj A ≅ B) : IsCommMonObj A.X := by
  let f : j.F.obj A.X ⟶ B.X := e.hom.hom
  let : IsIso f := inferInstanceAs (IsIso e.hom.hom)
  let := j.ff.faithful
  have hm : Functor.LaxMonoidal.μ j.F A.X A.X ≫ j.F.map μ[A.X] ≫ f =
      (f ⊗ₘ f) ≫ μ[B.X] := by
    rw [← Category.assoc]
    exact IsMonHom.mul_hom e.hom.hom
  constructor
  apply j.F.map_injective
  apply (cancel_mono f).mp
  apply (cancel_epi (Functor.LaxMonoidal.μ j.F A.X A.X)).mp
  rw [j.F.map_comp,Category.assoc,Functor.LaxBraided.braided_assoc,hm,
    ← braiding_naturality_assoc,IsCommMonObj.mul_comm]

theorem regular_iso (A : Mon X.C) (ha : IsConnectedEtaleAlgebraObject k A.X)
    (mem : j.F.essImage A.X) (dim : fusionFPDim k A.X = (Nat.card G : ℝ)) :
    Nonempty (A ≅ algebra j.F) := by
  let := j.ff.full
  let := j.ff.faithful
  let := ha.1.1
  obtain ⟨B,⟨e⟩⟩ := (j.F.essImage_mapMon (M := A)).mpr mem
  let := reflect_comm j B A e
  have nz : ¬ IsZero B.X := fun z => ha.not_isZero
    ((j.F.map_isZero z).of_iso ((Mon.forget _).mapIso e.symm))
  obtain ⟨q⟩ := functions_point B nz
  let f : A ⟶ algebra j.F := e.inv ≫ j.F.mapMon.map q
  let := ha.splitMono f.hom (etale j).not_isZero
  let := isIso_of_epi_of_fusionFPDim k (retraction f.hom) ((regular_dim j).trans dim.symm)
  let : IsIso ((Mon.forget _).map f) := IsIso.of_mono_retraction f.hom
  let := isIso_of_reflects_iso f (Mon.forget _)
  exact ⟨asIso f⟩

theorem full_algebra_unique [Fintype (SimpleClass X.C)] (S : ClosedSimpleClasses k X.C) (t : S.Tannakian)
    (A B : Mon X.C) (ha : IsConnectedEtaleAlgebraObject k A.X)
    (hb : IsConnectedEtaleAlgebraObject k B.X)
    (a : S.property A.X) (b : S.property B.X)
    (da : fusionFPDim k A.X = S.fpDim) (db : fusionFPDim k B.X = S.fpDim) :
    Nonempty (A ≅ B) := by
  let := S.inheritedSymmetry t.1
  obtain ⟨H,g,fin,⟨e⟩⟩ := (isTannakian_iff_exists_fdRep k S.Category).mp
    ((S.tannakian_iff t.1).mp t)
  let := Fintype.ofFinite H
  let : RigidCategory (FDRep k H) := FiniteGroupRepresentations.rigid k H
  have eq : S.fpDim = (Nat.card H : ℝ) := by
    rw [fpDim,fusionGlobalFPDim_equivalence k e.equiv,FiniteGroupRepresentations.globalFPDim]
  let p : LinearBraidedEmbedding k (FDRep k H) X.C :=
    { F := e.symm.equiv.functor ⋙ S.property.ι
      ff := e.symm.equiv.fullyFaithfulFunctor.comp S.property.fullyFaithfulι }
  have mem (V : X.C) (v : S.property V) : p.F.essImage V := by
    let W : S.Category := ⟨V,v⟩
    exact ⟨e.symm.equiv.inverse.obj W,⟨S.property.ι.mapIso (e.symm.equiv.counitIso.app W)⟩⟩
  obtain ⟨u⟩ := regular_iso p A ha (mem _ a) (da.trans eq)
  obtain ⟨v⟩ := regular_iso p B hb (mem _ b) (db.trans eq)
  exact ⟨u ≪≫ v.symm⟩

end CatLib.FusionSeries
