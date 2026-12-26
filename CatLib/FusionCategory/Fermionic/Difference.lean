/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:31:52 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.DiagonalDimension
public import CatLib.FusionCategory.Fermionic.Sixteen

/-! # Two minimal extensions differ by a fermionic category of dimension four -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

variable [Fintype (SimpleClass B.C)]
    (i : LinearBraidedEmbedding ℂ B.C X.C) (j : LinearBraidedEmbedding ℂ B.reverse.C Y.C)
    (p : Witt.Product X Y Z)

/-- Objects centralizing the first copy centralize the entire diagonal. -/
theorem block_central_of (V : X.C) (h : ∀ T, Centralizes V (i.F.obj T)) :
    Centralizes (p.F.obj V) (⨁ block i j p) := by
  apply Centralizes.biproduct_right
  intro a
  have l := (p.leftEmbedding.centralizes _ _).mpr (h a.rep)
  have m := (p.centralizer _).mp (p.G.obj_mem_essImage
    (j.F.obj (fusionDualClass ℂ a).rep)) V
  exact (l.symm.tensor_left m.symm).symm

theorem block_central (V : SVec ℂ) :
    Centralizes (p.F.obj (i.F.obj (B.base.F.obj V))) (⨁ block i j p) :=
  block_central_of i j p _ fun T => (i.centralizes _ _).mpr
    ((B.base.transparent _).mp (B.base.F.obj_mem_essImage V) T)

/-- The canonical diagonal of a common slightly degenerate subcategory
maps to a connected étale algebra in the product. -/
theorem connected_diagonal :
    ∃ A : Mon Z.C, IsConnectedEtaleAlgebraObject ℂ A.X ∧ Nonempty (A.X ≅ ⨁ block i j p) := by
  let l := i.trans p.leftEmbedding
  let m := j.trans p.rightEmbedding
  have h (V : B.C) (T : B.reverse.C) : Centralizes (l.F.obj V) (m.F.obj T) :=
    (p.centralizer _).mp (p.G.obj_mem_essImage (j.F.obj T)) (i.F.obj V)
  obtain ⟨A,c,s,⟨v⟩⟩ := diagonal_image B l.F m.F h
  let e : A.X ≅ ⨁ block i j p := v
  have ha : IsConnectedEtaleAlgebraObject ℂ A.X :=
    ⟨⟨c,s⟩, (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans (block_connected i j p)⟩
  exact ⟨A, ha, ⟨e⟩⟩

include i j p in
/-- Condense the canonical diagonal of the common subcategory. The first
copy of the odd line centralizes every diagonal block and survives. -/
theorem compare_extensions
    (dx : 2 * fusionGlobalFPDim (C := B.C) ℂ = fusionGlobalFPDim (C := X.C) ℂ)
    (dy : 2 * fusionGlobalFPDim (C := B.C) ℂ = fusionGlobalFPDim (C := Y.C) ℂ) :
    ∃ W : Witt.Model ℂ, W.HasFermion ∧ fusionGlobalFPDim (C := W.C) ℂ = 4 ∧
      classOf W = classOf X + classOf Y := by
  obtain ⟨A, ha, ⟨e⟩⟩ := connected_diagonal i j p
  have d := (fusionFPDim_iso ℂ e).trans (block_sum i j p)
  have f := ((oddLine.map B.base.F).map i.F).map p.F
  refine ⟨Z.condense A.X ha, Z.condense_fermion A.X ha f
    ((block_central i j p _).of_mono_right e.hom), ?_,
    (condensation Z A.X ha).symm.trans p.add.symm⟩
  let := ha.1.1
  let := LocalModules.braidedFusion ℂ A.X ha
  let := (LocalModules.braidedFusion ℂ A.X ha).rigid
  change fusionGlobalFPDim (C := LocalModules A.X) ℂ = 4
  rw [LocalModules.globalFPDim ℂ A.X ha Z.nd, ← p.globalFPDim, ← dx, ← dy, d]
  have pos := zero_lt_one.trans_le (one_le_fusionGlobalFPDim ℂ B.C)
  field_simp
  ring

omit [Fintype (SimpleClass B.C)] in
theorem Extends.difference (x : Extends B X) (y : Extends B Y) :
    ∃ W : Witt.Model ℂ, W.HasFermion ∧ fusionGlobalFPDim (C := W.C) ℂ = 4 ∧
      classOf W = classOf X - classOf Y := by
  let := SimpleClass.fintype ℂ B.C
  obtain ⟨a,ha⟩ := x
  obtain ⟨b,hb⟩ := y
  rw [sub_eq_add_neg, ← reverse_class]
  exact compare_extensions (B := B) (X := X) (Y := Y.reverse) a (reversed b)
    (X.tensorProduct Y.reverse) ((SuperWitt.isMinimalExtension_iff a).mp ha)
    ((SuperWitt.isMinimalExtension_iff b).mp hb)

end CatLib.Fermionic
