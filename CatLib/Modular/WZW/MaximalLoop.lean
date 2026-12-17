/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:58:39 +08:00
-/
module

public import CatLib.Modular.WZW.LongestLoop
public import CatLib.Modular.WZW.MaximalHeight

/-! # Central characters at arbitrary dominant top degrees

Projection to the maximum height removes every nonconstant root factor.
This uses no division by a factorial of the highest weight, even on
weights outside the shifted alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
  {X : t.TypeOneModules k} (Y : t.TypeOneModules k) (a : Fin t.rank → ℕ)
  {x : X.obj.obj.V}

theorem loop_top_apply (hx : X.obj.p.proj (fun i => (a i : ℤ)) x = x)
    (hm : ∀ i, t.height (X.obj.p.degree i) ≤ t.height (fun i => (a i : ℤ))) :
    ((h.loop Y).app X).hom.val.hom.hom x = t.probeValue k Y a • x := by
  let := Y.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.obj.V)
  rw [t.probeValue_eq]
  let b : Weight t (t.level a) := ⟨a, le_rfl⟩
  exact partial_monodromy_probe X.property Y.property
    ((h.crossing X Y).hom.hom ≫ (h.crossing Y X).hom.hom)
    (fun _ => rfl) b hm hx

theorem loop_top [Simple X] (hx : X.obj.p.proj (fun i => (a i : ℤ)) x = x) (hn : x ≠ 0)
    (hm : ∀ i, t.height (X.obj.p.degree i) ≤ t.height (fun i => (a i : ℤ))) :
    (h.loop Y).app X = t.probeValue k Y a • 𝟙 X := by
  let : Simple X.obj := simple_underlying X
  apply (typeOne (t.quantumDatum k)).ι.map_injective
  apply WeightModule.hom_ext_of_cyclic _ _ (X.obj.cyclic hx hn)
  exact h.loop_top_apply Y a hx hm

end CatLib.WZW.DynkinType.LongestAction
