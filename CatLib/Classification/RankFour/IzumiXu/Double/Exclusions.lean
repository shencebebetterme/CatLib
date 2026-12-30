/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:15:24 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Symmetric01
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Symmetric02
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Symmetric11
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Symmetric12
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Symmetric22
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.SymmetricPair
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Alternating00
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Alternating11
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.Alternating22
public import CatLib.Classification.RankFour.IzumiXu.Double.Checks.AlternatingPair

/-! # Exhaustion of the two-copy types -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem possibilities : ∀ (s p : Bool) (i j : Group),
    let c : Choice := ⟨s,p,i,j⟩
    ((p = true → i = 0 ∧ j = 0) ∧ (i ≠ j → s = false ∧ i < j)) →
    c = .basic ∨
    c = ⟨false,false,0,1⟩ ∨
    c = ⟨false,false,0,2⟩ ∨
    c = ⟨false,false,1,1⟩ ∨
    c = ⟨false,false,1,2⟩ ∨
    c = ⟨false,false,2,2⟩ ∨
    c = ⟨false,true,0,0⟩ ∨
    c = ⟨true,false,0,0⟩ ∨
    c = ⟨true,false,1,1⟩ ∨
    c = ⟨true,false,2,2⟩ ∨
    c = ⟨true,true,0,0⟩ := by
  decide +kernel

/-- Only the symmetric pairing, trivial residual characters and
trivial rotation exponents are compatible with the pentagons. -/
theorem Positioned.basic {R : Data} {c : Choice} {η : ℂ} (h : Positioned R c η) :
    c = .basic := by
  rcases c with ⟨s,p,i,j⟩
  rcases possibilities s p i j h.valid with
    q|e|e|e|e|e|e|e|e|e|e
  · exact q
  · exact (Symmetric01.exclude (e ▸ h)).elim
  · exact (Symmetric02.exclude (e ▸ h)).elim
  · exact (Symmetric11.exclude (e ▸ h)).elim
  · exact (Symmetric12.exclude (e ▸ h)).elim
  · exact (Symmetric22.exclude (e ▸ h)).elim
  · exact (SymmetricPair.exclude (e ▸ h)).elim
  · exact (Alternating00.exclude (e ▸ h)).elim
  · exact (Alternating11.exclude (e ▸ h)).elim
  · exact (Alternating22.exclude (e ▸ h)).elim
  · exact (AlternatingPair.exclude (e ▸ h)).elim

end CatLib.IzumiXu.Classification.Double
