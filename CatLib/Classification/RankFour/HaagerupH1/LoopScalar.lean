/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:14:54 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Graph
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.FusionCategory.Grothendieck.TableSplittings
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.CategoryTheory.Monoidal.Duality.SelfPairing

/-! # The self-pairing invariant of the Haagerup generator -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open FusionTable TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "L" => Model.haagerupH1.table_laws
variable (P : Realization ℂ L)

theorem trivial_automorphisms : Model.haagerupH1.table.HasTrivialAutomorphisms := by
  decide +kernel

theorem based_iff (Q : Realization ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔ IsTensorEquivalent ℂ P.C Q.C :=
  Model.haagerupH1.table_laws.based_iff P.identification Q.identification trivial_automorphisms

abbrev line (i : Vertex) : P.C := (P.labels i).rep

abbrev rootIso : line P 0 ≅ 𝟙_ P.C :=
  Model.haagerupH1.table_laws.unitRepIso ℂ P.labels P.table_eq

abbrev pairing : ExactPairing (line P 1) (line P 1) :=
  Model.haagerupH1.table_laws.selfPairing ℂ P.labels P.table_eq 1 rfl

/-- Closing a self-pairing on label one needs no pivotal or spherical choices. -/
def loopScalar : ℂ := FusionCenter.pairingTrace ℂ (pairing P) (pairing P)

theorem close :
    (pairing P).coevaluation' ≫ (pairing P).evaluation' = loopScalar P • 𝟙 (𝟙_ P.C) :=
  (FusionCenter.pairingTrace_eq_iff ℂ _ _ _).mp rfl

theorem loopScalar_of_equivalence (Q : Realization ℂ L) (h : IsTensorEquivalent ℂ P.C Q.C) :
    loopScalar P = loopScalar Q := by
  obtain ⟨E,mon,add,lin⟩ := (isTensorEquivalent_iff ℂ P.C Q.C).mp h
  obtain ⟨e⟩ := Model.haagerupH1.table_laws.map_simple P.identification Q.identification
    E trivial_automorphisms 1
  let := pairing P
  let := pairing Q
  have c := SelfPairing.map_iso (X := line P 1) (Z := line Q 1) E.functor e
    (fun f => ⟨endScalar ℂ f,(HasScalarEnd.smul_id f).symm⟩) (close P)
  let := FusionCategory.simpleUnit (C := Q.C) ℂ
  exact smul_left_injective ℂ (id_nonzero (𝟙_ Q.C)) (c.symm.trans (close Q))

end CatLib.RankFour.HaagerupH1
