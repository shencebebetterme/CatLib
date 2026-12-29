/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:13:47 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Step
public import CatLib.FusionCategory.Witt.GluingFactor

/-! # The centralizer formulation of a step in a composition series -/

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

open scoped CategoryTheory.Obj
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {D : Type (u+1)} [CategoryTheory.Category.{u} D] [BraidedFusionCategory k D]

def transparent (A : D) [MonObj A] (a : IsConnectedEtaleAlgebraObject k A)
    (tr : ∀ V, Centralizes V A) :
    letI := a.1.1
    letI := LocalModules.braidedFusion k A a
    letI := RightModules.fusion k A a
    letI := RightModules.braidedOfTransparent A tr
    LinearBraidedEquivalence k (LocalModules A) (RightModules A) := by
  let := a.1.1
  let := LocalModules.braidedFusion k A a
  let := RightModules.fusion k A a
  let := RightModules.braidedOfTransparent A tr
  let F := (IsLocalModule A).ι
  let : F.IsEquivalence := {
    essSurj := ⟨fun M => ⟨⟨M,isLocalModule_of_centralizes M (tr M.A)⟩,⟨Iso.refl _⟩⟩⟩ }
  let : F.Braided := { braided := fun M N =>
    (Category.id_comp _).trans (Category.comp_id _).symm }
  exact { equiv := F.asEquivalence, braided := inferInstanceAs F.Braided,
          additive := inferInstanceAs F.Additive, linear := inferInstanceAs (F.Linear k) }

variable (I : LinearBraidedEmbedding k D X.C) (p : LinearBraidedEmbedding k (FDRep k G) D)
    (test : ∀ W, I.F.essImage W ↔ ∀ V, Centralizes (I.F.obj (p.F.obj V)) W)

include test in
theorem centralizer_dim :
    (Nat.card G : ℝ) * fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := X.C) k := by
  let := SimpleClass.fintype k X.C
  let := SimpleClass.fintype k D
  let j := p.trans I
  have eq := (image j).fpDim_mul_centralizer_of_ambient_nondegenerate X.nd
  rw [image_dim, image,FusionImage.centralizer_eq k j.F j.ff I.F I.ff test,FusionImage.fpDim] at eq
  exact eq

include test in
omit [IsAlgClosed k] [CharZero k] [Fintype G] in
theorem centralizer_transparent (V : FDRep k G) (W : D) : Centralizes W (p.F.obj V) :=
  ((I.centralizes _ _).mp ((test _).mp (I.F.obj_mem_essImage W) V)).symm

@[instance_reducible] def quotientStructure (tr : ∀ V W, Centralizes W (p.F.obj V)) :
    BraidedFusionCategory k (Modules p.F) := by
  let := p.ff.full
  let := p.ff.faithful
  exact Deequivariantization.braidedFusion p.F tr

def centralizerEquivalence :
    letI := quotientStructure p (centralizer_transparent I p test)
    LinearBraidedEquivalence k (Modules p.F) (reduce (p.trans I)).C := by
  let := p.ff.full
  let := p.ff.faithful
  let A := (algebra p.F).X
  have a : IsConnectedEtaleAlgebraObject k A := functionAlgebra_connectedEtale p.F
  let := a.1.1
  let := LocalModules.braidedFusion k A a
  let := (LocalModules.braidedFusion k A a).rigid
  let := RightModules.fusion k A a
  let tr := centralizer_transparent I p test (functionAlgebra k G).X
  let := RightModules.braidedOfTransparent A tr
  let T := transparent A a tr
  have b := a.map I.F I.ff
  let := b.1.1
  let := LocalModules.braidedFusion k (I.F.obj A) b
  let := (LocalModules.braidedFusion k (I.F.obj A) b).rigid
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) I.F).2
  let F := LocalModules.map I.F A
  let br : F.Braided := mapBraidedOfPreservesCoequalizers I.F A
  let add : F.Additive := map_additive I.F A
  let lin : F.Linear k := map_linear I.F A k
  have dim : fusionFPDim k A = Nat.card G := by
    change fusionFPDim k (p.F.obj (functions k G)) = _
    rw [fusionFPDim_map k p.F (fun V W => (Functor.Monoidal.μIso p.F V W).symm)
      (Functor.Monoidal.εIso p.F).symm,fusionFPDim_eq_finrank,
      Module.finrank_eq_nat_card_basis (Pi.basisFun k G)]
  let : F.IsEquivalence := FusionImage.isEquivalence_of_globalFPDim k F
    (mapFullyFaithful I.F A I.ff) (by
      rw [fusionGlobalFPDim_equivalence k T.equiv,RightModules.globalFPDim k A a,
        LocalModules.globalFPDim k _ b X.nd, ← centralizer_dim I p test,
        fusionFPDim_map k I.F (fun V W => (Functor.Monoidal.μIso I.F V W).symm)
          (Functor.Monoidal.εIso I.F).symm,dim]
      field_simp)
  let E : LinearBraidedEquivalence k (LocalModules A) (LocalModules (I.F.obj A)) :=
    { equiv := F.asEquivalence, braided := br, additive := add, linear := lin }
  let R := isoChange (X := X) (I.F.mapMon.obj (algebra p.F)) _ b (etale (p.trans I))
    ((Functor.mapMonCompIso (F := p.F) (G := I.F)).app (functionAlgebra k G))
  exact (T.symm.trans E).trans R

/-- The formulation of a single step using the de-equivariantization
of the full Müger centralizer, as in Natale's Definition 3.5. -/
theorem step_of_centralizer [IsSimpleGroup G]
    (E : letI := quotientStructure p (centralizer_transparent I p test)
         LinearBraidedEquivalence k (Modules p.F) Y.C) : Step X (factor G) Y := by
  let := quotientStructure p (centralizer_transparent I p test)
  exact .rep (p.trans I) ((centralizerEquivalence I p test).symm.trans E)

end CatLib.FusionSeries
