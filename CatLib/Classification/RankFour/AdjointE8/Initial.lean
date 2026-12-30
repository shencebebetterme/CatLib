/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:13:59 +08:00
-/
module

public import CatLib.Classification.RankFour.FourWords
public import CatLib.Classification.RankFour.AdjointE8.Assemble

/-! # Comparisons along leftmost reductions -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open ActionComparison FourWords
variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D] {F : C ⥤ D}
    {A Y : C ⥤ C} {B V : D ⥤ D} {X : C} {X' : D}
local infixl:77 " ⊙ " => ActionComparison.step

namespace Diagram
variable (J : Diagram A Y) (K : Diagram B V)
    (d : SchurGenerators ℂ (Fin 4) C) (h : d.obj = words A Y X)
    [F.Additive] [F.Linear ℂ] [A.Additive] [A.Linear ℂ] [Y.Additive] [Y.Linear ℂ]
    [B.Additive] [B.Linear ℂ] [V.Additive] [V.Linear ℂ]
    (x : X' ≅ F.obj X) (a : B.obj X' ≅ F.obj (A.obj X))
    (m : V.obj (B.obj X') ≅ F.obj (Y.obj (A.obj X))) (y : V.obj X' ≅ F.obj (Y.obj X))

include d h a m y

set_option maxHeartbeats 2300000

/-- At the unit, identify AA and YY by their direct summands and YA by
the central crossing. At the mixed letter, use the same decompositions
after the initial A. The common word AAY is compared along AA first. -/
theorem initial :
    ∃ (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F),
      J.Aligned K p q x ∧ J.MixedSquare K p q (x ⊙ p) := by
  obtain ⟨aa,cup,fork⟩ := J.matchA K F (𝟭 D) x a
  obtain ⟨yy,unit,single,mixed⟩ := J.matchY K F (𝟭 D) x y m
  obtain ⟨aay,cu,fo⟩ := J.matchA K (Y ⋙ F) V y m
  obtain ⟨ayy,u,s,b⟩ := J.matchY K F (𝟭 D) a m aay
  let ya := (K.pass.app X').symm ≪≫ m ≪≫ F.mapIso (J.pass.app X)
  let aya := (K.pass.app (B.obj X')).symm ≪≫ aay ≪≫ F.mapIso (J.pass.app (A.obj X))
  obtain ⟨p,px,pa,pm,py⟩ := extend_steps d h x a m y a aa aya ya
  obtain ⟨q,qx,qa,qm,qy⟩ := extend_steps d h x a m y y m ayy yy
  have e : aa ⊙ q = aay := by
    have r : TransportSquare.Commutes x aa (J.cup.i.app X) (K.cup.i.app X') := cup
    have t : TransportSquare.Commutes a aa (J.fork.i.app X) (K.fork.i.app X') := fork
    have v := r.map q
    have w := t.map q
    rw [qx] at v
    rw [qa] at w
    exact Iso.ext (K.testA_map X' V (v.trans cu.symm) (w.trans fo.symm))
  refine ⟨p,q,⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩⟩,?_⟩
  · rw [px,pa]; exact cup
  · rw [px,pa]; exact fork
  · rw [px,qx,qa,py]; simp [TransportSquare.Commutes,ya]
  · rw [qx,qy]; exact unit
  · rw [qx,qy]; exact single
  · rw [px,qa,qx,qy]; exact mixed
  · rw [px]
    constructor
    · rw [pa,qa,e,pm]; simp [TransportSquare.Commutes,aya]
    · rw [qa,qm]; exact u
    · rw [qa,qm]; exact s
    · rw [pa,e,qa,qm]; exact b

end Diagram

end CatLib.RankFour.AdjointE8
