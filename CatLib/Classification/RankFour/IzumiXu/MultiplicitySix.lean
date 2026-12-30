/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:19:27 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Canonical
public import CatLib.Classification.RankFour.IzumiXu.Double.Exclusions
public import CatLib.Classification.RankFour.IzumiXu.Double.Scaling
public import CatLib.Classification.RankFour.IzumiXu.ModelParameters
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Completeness at multiplicity six -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory FusionMultiplicity
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (s : Branch)

open TensorCategory

namespace Double

theorem basic_position {R : Data} {ε : ℂ} (h : Form R ε) :
    ∃ (U : (rules .six).VertexGauge ℂ) (η : ℂ),
      ε = 1 ∧ zeta (U • R) = zeta R ∧ vac (U • R) = vac R ∧
      Positioned (U • R) .basic η := by
  obtain ⟨U,c,η,t,z,v,p⟩ := canonical h
  have k := p.basic
  subst c
  exact ⟨U,η,t,z,v,p⟩

/-- At multiplicity six no permutation of simple objects is needed. -/
theorem gauge_of_matching {R T : Data} {ε δ : ℂ}
    (h : Form R ε) (k : Form T δ) (v : vac R = vac T) (z : zeta R = zeta T) :
    ∃ U : (rules .six).VertexGauge ℂ, U • R = T := by
  obtain ⟨U,η,_,a,b,p⟩ := basic_position h
  obtain ⟨V,θ,_,l,m,q⟩ := basic_position k
  obtain ⟨u,e⟩ := p.matching q (b.trans (v.trans m.symm)) (a.trans (z.trans l.symm))
  refine ⟨V⁻¹ * (gauge (rescale u) * U),?_⟩
  rw [mul_smul,mul_smul]
  change V⁻¹ • rebase (U • R) (rescale u) = T
  rw [e,inv_smul_smul]

end Double

/-- Any rigid solution is determined up to gauge by its bicharacter
and its vacuum. In particular its Frobenius–Schur sign is positive. -/
theorem complete_six : Complete .six Double.coord where
  sign h := by
    obtain ⟨_,_,q,_⟩ := Double.basic_position h
    exact q
  equivalent {R T ε δ} h k v z := by
    obtain ⟨U,e⟩ := Double.gauge_of_matching h k v z
    exact (R.change_basis U).trans ((U • R).equal_systems T e)

end CatLib.IzumiXu.Classification
