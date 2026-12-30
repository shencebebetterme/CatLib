/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:17:33 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Regular
public import CatLib.FusionCategory.Grothendieck.RealizationResize
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # The Haagerup loop determines the unmarked fusion category -/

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

open Connection
variable {P : Realization ℂ L}

/-- Every vertex occurs in one of the first four powers. The path from
the root through the graph is 0, 1, 3, 2. -/
theorem cover (h : Vertical (line P) (tensorRight (line P 1)) Edge)
    (i : SimpleClass P.C) : ∃ n, Nonempty (Retract i.rep (TensorLink.tower (line P 1) n)) := by
  let U := TensorLink.tower (line P 1)
  let step {x y : Vertex} {n : ℕ} (a : Retract (line P x) (U n)) (e : Edge x y) :
      Retract (line P y) (U (n+1)) :=
    (show Retract (line P y) (line P x ⊗ line P 1) from
      ⟨h.into x y,h.out x y,h.dual x y e⟩).trans (a.map (tensorRight _))
  let a : Retract (line P 0) (U 0) := .ofIso (rootIso P)
  let b := step a (by decide : Edge 0 1)
  let c := step b (by decide : Edge 1 3)
  let d := step c (by decide : Edge 3 2)
  obtain ⟨i,rfl⟩ := P.labels.surjective i
  fin_cases i
  · exact ⟨0,⟨a⟩⟩
  · exact ⟨1,⟨b⟩⟩
  · exact ⟨3,⟨d⟩⟩
  · exact ⟨2,⟨c⟩⟩

variable (P Q : Realization ℂ L)

theorem loopScalar_sq : loopScalar P ^ 2 = loopScalar P + 3 := by
  obtain ⟨p,t,_⟩ := regular_frame P
  rw [← t,p.sq]

/-- Matching normalized regular connections reconstruct a strong monoidal
structure on the equivalence matching the four simples. -/
theorem equivalence_of_frames (P Q : Realization.{1,0} ℂ L) {p : Parameter}
    (A : Frame (line P) (regularSwap P) p) (B : Frame (line Q) (regularSwap Q) p) :
    IsTensorEquivalent ℂ P.C Q.C := by
  obtain ⟨q,s⟩ := IsAlgClosed.exists_pow_nat_eq p.square (by decide : 0 < (2 : ℕ))
  obtain ⟨J,j⟩ := A.normal s
  obtain ⟨K,k⟩ := B.normal s
  obtain ⟨E,lin,⟨e⟩⟩ := (simpleLines P).equivalence (k := ℂ) (simpleLines Q)
  let := Functor.additive_of_preserves_binary_products E.functor
  let u : 𝟙_ Q.C ≅ E.functor.obj (𝟙_ P.C) :=
    (rootIso Q).symm ≪≫ e 0 ≪≫ E.functor.mapIso (rootIso P)
  have c := j.equal k
  rw [J.entries,K.entries] at c
  refine (isTensorEquivalent_iff ℂ P.C Q.C).mpr ⟨E,Nonempty.some ?_,inferInstance,lin⟩
  refine monoidal_of_cells ((simpleLines P).generators ℂ) rfl J.basis K.basis
    e u J.h J.g K.h K.g c (fun i => ?_) (cover J.h)
  obtain ⟨n,⟨r⟩⟩ := cover J.h i
  exact ⟨n,⟨r.trans (ActionLink.towerLevel (line P 1) n).retract⟩⟩

/-- No chosen self-dual form, adjunction, or pivotal structure enters
the classification statement. Object and morphism universes may differ. -/
theorem loopScalar_eq_iff :
    loopScalar P = loopScalar Q ↔ IsTensorEquivalent ℂ P.C Q.C := by
  refine ⟨fun h => ?_,loopScalar_of_equivalence P Q⟩
  let P' := Realization.resize.{1,0} P
  let Q' := Realization.resize.{1,0} Q
  have a := Realization.resize_equivalent.{1,0} P
  have b := Realization.resize_equivalent.{1,0} Q
  obtain ⟨p,t,⟨J⟩⟩ := regular_frame P'
  obtain ⟨r,u,⟨K⟩⟩ := regular_frame Q'
  have e : p = r := Parameter.ext (t.trans ((loopScalar_of_equivalence _ _ a).trans
    (h.trans ((loopScalar_of_equivalence _ _ b).symm.trans u.symm))))
  subst r
  exact a.symm.trans ((equivalence_of_frames P' Q' J K).trans b)

end CatLib.RankFour.HaagerupH1
