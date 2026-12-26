/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:43:19 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Embedding
public import CatLib.FusionCategory.Fermionic.Extension

/-! # The original marking remains a minimal extension -/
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

abbrev fermion := i.F.obj (B.base.F.obj (SVec.oddLine ℂ))

theorem isFermion : IsFermion (fermion i) := (oddLine.map B.base.F).map i.F

theorem neutral (V : B.C) : Centralizes (fermion i) (i.F.obj V) :=
  (i.centralizes _ _).mpr ((B.base.transparent _).mp (B.base.F.obj_mem_essImage _) V)

abbrev model := Witt.ofCategory ℂ (Total (isFermion i) X.nd) (nondegenerate (isFermion i) X.nd)

def marking : LinearBraidedEmbedding ℂ B.C (model i).C :=
  embedding (isFermion i) X.nd i (neutral i)

theorem minimal (h : SuperWitt.IsMinimalExtension B X i) :
    SuperWitt.IsMinimalExtension B (model i) (marking i) := by
  let F := includePiece (isFermion i) X.nd
  let J := marking i
  apply (B.base.minimal_iff (marking i)).mpr
  intro W
  constructor
  · rintro ⟨Y,⟨e⟩⟩ V
    exact ((J.centralizes _ _).mpr ((B.base.transparent _).mp
      (B.base.F.obj_mem_essImage V) Y)).of_mono_right e.inv
  intro t
  have sub (j : SimpleClass (model i).C) (u : j.rep ⟶ W) [IsSplitMono u] : J.F.essImage j.rep := by
    obtain ⟨l,rfl⟩ := (labels (isFermion i) X.nd).surjective j
    let (A : (model i).C) : Mono (A ◁ u) := inferInstanceAs (Mono ((tensorLeft A).map u))
    have a (V : SVec ℂ) : Centralizes (i.F.obj (B.base.F.obj V)) l.rep :=
      (even_centralizes (isFermion i) X.nd _ (neutral i (B.base.F.obj V))
        (label (isFermion i) l)).mp (((t V).of_mono_right u).of_mono_right
          (repIso (isFermion i) X.nd l).inv)
    obtain ⟨Y,⟨e⟩⟩ := ((B.base.minimal_iff i).mp h l.rep).mpr a
    exact ⟨Y,⟨F.mapIso (Piece.iso (X := even (isFermion i) _ (neutral i Y))
      (Y := label (isFermion i) l) e) ≪≫ (repIso (isFermion i) X.nd l).symm⟩⟩
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition ℂ W
  have a (l : Fin n) := sub (v l) (biproduct.ι (fun r => (v r).rep) l ≫ e.inv)
  choose Y w using a
  exact ⟨⨁ Y,⟨J.F.mapBiproduct Y ≪≫ biproduct.mapIso (fun l => (w l).some) ≪≫ e.symm⟩⟩

end CatLib.Fermionic.Zest
