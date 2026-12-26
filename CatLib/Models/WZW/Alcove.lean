/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:21:35 +08:00
-/
module

public import CatLib.Models.WZW.Core
public import CatLib.Modular.WZW.AlcoveVerlinde
public import CatLib.Modular.WZW.TypeAClosure

/-! # Quantum-group models indexed by the full alcove

The construction uses the actual Hopf pairing of the simple modules.
In type A the vector-product calculation supplies tensor closure at
every level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Model
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- All alcove labels survive. Closure of their products gives a modular model. -/
def ofSurvivingClosed {t : DynkinType} {k : ℕ} {h : t.LongestAction k}
    (hc : h.SurvivingClosed) : Model t k where
  C := hc.Supported
  modular := hc.modular
  labels := hc.alcoveLabels
  line := hc.alcoveLine
  repIso := hc.alcoveLineIso
  twist := hc.alcoveTwist

theorem ofSurvivingClosed_sMatrix {t : DynkinType} {k : ℕ} {h : t.LongestAction k}
    (hc : h.SurvivingClosed) (a b : Weight t k) :
    let m := ofSurvivingClosed hc
    (RibbonCategory.ribbon (C := m.C)).sMatrix ℂ (m.labels a) (m.labels b) =
      h.dimension a * b.actualCharacter a :=
  hc.alcove_sMatrix a b

/-- The normalized modular data, uniformly for all surviving alcoves. -/
theorem ofSurvivingClosed_normalizedS {t : DynkinType} {k : ℕ} {h : t.LongestAction k}
    (hc : h.SurvivingClosed) (hd : ∀ a : Weight t k, h.dimension a = (a.qdim : ℂ)) :
    let m := ofSurvivingClosed hc
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      ((RibbonCategory.ribbon (C := m.C)).sMatrix ℂ).submatrix m.labels m.labels =
      t.normalizedS k :=
  hc.alcove_normalizedS hd

/-- The categorical Verlinde formula for this choice of simple representatives. -/
theorem ofSurvivingClosed_verlinde_finrank {t : DynkinType} {k : ℕ} {h : t.LongestAction k}
    (hc : h.SurvivingClosed) (hd : ∀ a : Weight t k, h.dimension a = (a.qdim : ℂ))
    (a b c : Weight t k) :
    let m := ofSurvivingClosed hc
    t.verlinde k a b c = (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  hc.alcove_verlinde_finrank hd a b c

/-- The type A quantum-group construction, including level zero. -/
def quantumA (n k : ℕ) [NeZero n] : Model (.A n (NeZero.pos n)) k :=
  ofSurvivingClosed (TypeA.closed (NeZero.pos n) k)

theorem quantumA_sMatrix (n k : ℕ) [NeZero n]
    (a b : Weight (.A n (NeZero.pos n)) k) :
    let m := quantumA n k
    (RibbonCategory.ribbon (C := m.C)).sMatrix ℂ (m.labels a) (m.labels b) =
      ((DynkinType.A n (NeZero.pos n)).longestAction k).dimension a * b.actualCharacter a :=
  ofSurvivingClosed_sMatrix (TypeA.closed (NeZero.pos n) k) a b

end CatLib.WZW.Model
