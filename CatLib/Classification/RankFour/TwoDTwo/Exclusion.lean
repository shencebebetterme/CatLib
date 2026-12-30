/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:17:44 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Certificate
public import CatLib.Classification.RankFour.TwoDTwo.Codes

/-! # Exclusion by explicit integer combinations of the pentagon equations -/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000


namespace Certificate

def family (i : ℕ) := system (Spectrum.decode i)

abbrev Excluded := TwelfthRoot.Equations.Excluded family

def remaining : List ℕ := (List.range 5184).filter fun i =>
  (Spectrum.decode i).valid && i != Spectrum.standard.code

theorem unique (all : Excluded remaining) {X : Spectrum} {M : Matrices} {t : ℂ}
    (u : X.Matches M t) (h : X.valid = true) : X = Spectrum.standard := by
  by_cases a : X.code = Spectrum.standard.code
  · exact X.code_spec.2.symm.trans ((congrArg Spectrum.decode a).trans Spectrum.standard.code_spec.2)
  have q := solution u
  have r : (family X.code).Solution (t * M.C) (Spectrum.value M t) := by
    rw [family,X.code_spec.2]
    exact q
  apply (all r ?_).elim
  rw [remaining,List.mem_filter,List.mem_range]
  exact ⟨X.code_spec.1,by simp [X.code_spec.2,h,a]⟩

end Certificate
end CatLib.RankFour.TwoDTwo
