/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:24:47 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Induction
public import CatLib.FusionCategory.Witt.FermionCharge

/-! # Minimal extensions by diagonal fermion condensation -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

/-- The fiber of the minimal extension problem at a given super-modular category. -/
def Extends (B : SuperWitt.Model ℂ) (X : Witt.Model ℂ) : Prop :=
  ∃ i : LinearBraidedEmbedding ℂ B.C X.C, SuperWitt.IsMinimalExtension B X i

theorem Extends.baseChange (h : Extends B X) :
    SuperWitt.baseChange ℂ (classOf X) = SuperWitt.classOf B := by
  obtain ⟨i, hi⟩ := h
  exact SuperWitt.baseChange_of_minimalExtension i hi

/-- A full braided embedding in one factor descends to a minimal extension through
a centralizing algebra when free induction preserves Hom dimensions on that
factor and the local category has the prescribed dimension. -/
theorem Extends.of_freeOn (i : LinearBraidedEmbedding ℂ B.C X.C)
    (p : Witt.Product X Y Z) (A : Z.C) [MonObj A] (ha : IsConnectedEtaleAlgebraObject ℂ A)
    (c : ∀ V, Centralizes (p.F.obj (i.F.obj V)) A)
    (h : ∀ V W, Module.finrank ℂ (p.F.obj V ⟶ p.F.obj W ⊗ A) = Module.finrank ℂ (V ⟶ W))
    (dim : 2 * fusionGlobalFPDim (C := B.C) ℂ =
      fusionGlobalFPDim (C := X.C) ℂ * fusionGlobalFPDim (C := Y.C) ℂ / fusionFPDim ℂ A ^ 2) :
    Extends B (Z.condense A ha) := by
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A ha
  let := (LocalModules.braidedFusion ℂ A ha).rigid
  let j := i.trans p.leftEmbedding
  have eq (V W : B.C) : Module.finrank ℂ (j.F.obj V ⟶ j.F.obj W ⊗ A) =
      Module.finrank ℂ (V ⟶ W) := (h _ _).trans
    (LinearEquiv.ofBijective (i.F.mapLinearMap ℂ) (i.ff.map_bijective V W)).finrank_eq.symm
  let a : LinearBraidedEmbedding ℂ B.C (Z.condense A ha).C := {
    F := LocalModules.freeOn j.F A c
    ff := LocalModules.freeOnFullyFaithfulOfFinrank ℂ j.F A c j.ff ha.2 eq }
  refine ⟨a, (SuperWitt.isMinimalExtension_iff (B := B) (U := Z.condense A ha) a).mpr ?_⟩
  change _ = fusionGlobalFPDim (C := LocalModules A) ℂ
  rw [LocalModules.globalFPDim ℂ A ha Z.nd, ← p.globalFPDim, ← dim]

/-- Free induction works with any choice of connected étale algebra on
the sum of the unit and the diagonal boson. The predicate records additional
properties of the chosen multiplication. -/
theorem diagonal_with (h : Extends B X) (p : Witt.Product X Y Z)
    (g : Y.C) (hg : IsFermion g) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4)
    (P : Mon Z.C → Prop)
    (choose : ∀ (J : Z.C) [Simple J], (J ⊗ J ≅ 𝟙_ Z.C) → (β_ J J).hom = 𝟙 _ →
      ¬ Nonempty (J ≅ 𝟙_ Z.C) → ∃ _m : MonObj (𝟙_ Z.C ⊞ J),
        IsConnectedEtaleAlgebraObject ℂ (𝟙_ Z.C ⊞ J) ∧ P ⟨𝟙_ Z.C ⊞ J⟩) :
    ∃ A : Mon Z.C, ∃ ha : IsConnectedEtaleAlgebraObject ℂ A.X,
      P A ∧ fusionFPDim ℂ A.X = 2 ∧ Extends B (Z.condense A.X ha) := by
  let := SimpleClass.fintype ℂ Z.C
  let := FusionCategory.simpleUnit (C := Z.C) ℂ
  obtain ⟨i,hi⟩ := h
  let f := i.F.obj (B.base.F.obj (SVec.oddLine ℂ))
  have hf : IsFermion f := (oddLine.map B.base.F).map i.F
  let J := p.F.obj f ⊗ p.G.obj g
  have l := hf.map p.F
  have m := hg.map p.G
  have c := (p.centralizer _).mp (p.G.obj_mem_essImage g) f
  obtain ⟨s⟩ := l.tensor_square m
  have t := l.boson m c
  have inv : IsTensorInvertible J := ⟨J, ⟨s⟩, ⟨s⟩⟩
  let : Simple J := inv.simple
  let A := (𝟙_ Z.C) ⊞ J
  obtain ⟨al,ha,pred⟩ := choose J s t (p.ne_unit_of_fermions hf hg)
  have da : fusionFPDim ℂ A = 2 := by
    have u : fusionFPDim ℂ J = 1 := (fusionFPDim_iso ℂ (SimpleClass.repOfIso J)).symm.trans
      (fusionFPDim_rep_of_invertible ℂ (.of J) (inv.of_iso (SimpleClass.repOfIso J).symm))
    have v : fusionFPDim ℂ A = fusionFPDim ℂ (𝟙_ Z.C) + fusionFPDim ℂ J :=
      fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ Z.C) J) biprod.total
    rw [v, u, fusionFPDim_unit]
    norm_num
  refine ⟨⟨A⟩, ha, pred, da, Extends.of_freeOn i p A ha ?_ (diagonal_finrank p f hg) ?dim⟩
  case dim =>
    rw [da, dy, (SuperWitt.isMinimalExtension_iff i).mp hi]
    ring
  intro V
  have a : Centralizes (p.F.obj f) (p.F.obj (i.F.obj V)) :=
    (p.leftEmbedding.centralizes _ _).mpr (((B.base.minimal_iff i).mp hi _).mp (i.F.obj_mem_essImage V) _)
  have b := (p.centralizer _).mp (p.G.obj_mem_essImage g) (i.F.obj V)
  exact IsFermion.centralizes_sum (a.tensor_left b.symm).symm

/-- Condense the diagonal boson and recover the embedding by free induction. -/
theorem diagonal (h : Extends B X) (p : Witt.Product X Y Z)
    (g : Y.C) (hg : IsFermion g) (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ A : Mon Z.C, ∃ ha : IsConnectedEtaleAlgebraObject ℂ A.X,
      fusionFPDim ℂ A.X = 2 ∧ Extends B (Z.condense A.X ha) := by
  obtain ⟨A,ha,_,d,w⟩ := diagonal_with h p g hg dy (fun _ => True)
    (fun J _ s t n => ⟨BosonAlgebra.algebra s t,BosonAlgebra.connectedEtale s t n,trivial⟩)
  exact ⟨A,ha,d,w⟩

theorem Extends.shift (h : Extends B X) (y : Y.HasFermion)
    (dy : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ U : Witt.Model ℂ, Extends B U ∧ classOf U = classOf X + classOf Y := by
  suffices ∀ Z, Witt.Product X Y Z →
      ∃ U : Witt.Model ℂ, Extends B U ∧ classOf U = classOf X + classOf Y from
    this _ (X.tensorProduct Y)
  intro Z p
  obtain ⟨g,hg⟩ := y
  obtain ⟨A,ha,_,e⟩ := diagonal h p g hg dy
  exact ⟨_,e,(condensation Z A.X ha).symm.trans p.add.symm⟩

end CatLib.Fermionic
