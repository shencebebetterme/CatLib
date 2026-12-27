/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:22:24 +08:00
-/
module

public import CatLib.Models.SlTwo.E6Algebra
public import CatLib.Models.SlTwo.ExtensionSeries

/-! # The unique extension of level ten and rank six -/

@[expose] public section
namespace CatLib.SlTwo.SU2.E6
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem mult (i : Weight 10) : Module.finrank ℂ (line 10 i ⟶ algebra.X) =
    if i.val ∈ ({0,6} : Finset ℕ) then 1 else 0 := by
  let t : (labels 10 6).rep ≅ J := SimpleClass.repOfIso J
  let e : (𝟙_ (SU2 10)) ⊞ (labels 10 6).rep ≅ algebra.X :=
    biprod.mapIso (Iso.refl _) t
  exact (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq.trans (mult_pair 6 (by decide) i)

theorem rank : Nat.card (SimpleClass (RightModules algebra.X)) = 6 :=
  rank_e6 _ etale.1.2 mult

theorem unique (A : Mon (SU2 10)) (h : IsConnectedEtaleAlgebraObject ℂ A.X)
    (r : Nat.card (SimpleClass (RightModules A.X)) = 6) :
    Nonempty (A ≅ algebra) :=
  e6_unique A algebra h etale r rank

end CatLib.SlTwo.SU2.E6
