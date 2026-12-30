/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:54:14 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Rotation
public import CatLib.Classification.RankFour.IzumiXu.Double.Pairing

/-! # Discrete parameters of the two-copy normal form -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification.Double
open FusionMultiplicity Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Discrete parameters after diagonalizing the projective action
and the residual rotation. The two roots are ordered. -/
structure Choice where
  skew : Bool
  paired : Bool
  first : Group
  second : Group
  deriving DecidableEq

namespace Choice

def basic : Choice := ⟨false,false,0,0⟩

def Valid (c : Choice) : Prop :=
  (c.paired = true → c.first = 0 ∧ c.second = 0) ∧
  (c.first ≠ c.second → c.skew = false ∧ c.first < c.second)

def sign (c : Choice) : ℂ := if c.skew then -1 else 1

def index (c : Choice) (d : Copy) := if d = 0 then c.first else c.second

def rotation (c : Choice) (z η : ℂ) : Mat :=
  diagonal fun d => c.sign * base z *
    (if c.paired then η else phase z (c.index d))

def form (c : Choice) : Mat :=
  if c.first = c.second then hyperbolic c.sign else 1

end Choice

/-- An arbitrary rigid solution in canonical coordinates. The remaining
degrees of freedom are in the four-slot core. -/
structure Positioned (R : Data) (c : Choice) (η : ℂ) : Prop extends Form R c.sign where
  valid : c.Valid
  root : η ^ 3 = zeta R
  diagonal : act R 1 = action (zeta R) c.paired 1
  turn : rot R = c.rotation (zeta R) η
  pairing : cap R = c.form

/-- The vertex gauge is recorded explicitly. -/
def Selected (R : Data) (ε : ℂ) : Prop :=
  ∃ (U : (rules .six).VertexGauge ℂ) (c : Choice) (η : ℂ),
    ε = c.sign ∧ zeta (U • R) = zeta R ∧ vac (U • R) = vac R ∧ Positioned (U • R) c η

variable {R : Data} {ε : ℂ}

theorem Selected.before (U : Matˣ) (h : Selected (rebase R U) ε) : Selected R ε := by
  obtain ⟨V,c,η,t,e,w,h⟩ := h
  refine ⟨V * gauge U,c,η,t,?_⟩
  rw [mul_smul]
  exact ⟨e.trans (zeta_rebase R U),w.trans (vac_rebase R U),h⟩

theorem select (h : Form R ε) (U : Matˣ) (c : Choice) (η : ℂ)
    (s : ε = c.sign) (v : c.Valid) (r : η ^ 3 = zeta R)
    (a : U.val * act R 1 = action (zeta R) c.paired 1 * U.val)
    (j : U.val * rot R = c.rotation (zeta R) η * U.val)
    (w : U.val * (cap R * U.valᵀ) = c.form) : Selected R ε := by
  subst ε
  refine ⟨gauge U,c,η,rfl,zeta_rebase R U,vac_rebase R U,h.reduced U,v,?_,?_,?_,?_⟩
  · exact r.trans (zeta_rebase R U).symm
  · change act (rebase R U) 1 = action (zeta (rebase R U)) _ _
    rw [zeta_rebase]
    exact U.isUnit.mul_left_inj.mp ((act_rebase R U 1).trans a)
  · change rot (rebase R U) = c.rotation (zeta (rebase R U)) η
    rw [zeta_rebase]
    exact U.isUnit.mul_left_inj.mp ((rot_rebase R U).trans j)
  · exact (cap_rebase R U).trans w

end CatLib.IzumiXu.Classification.Double
