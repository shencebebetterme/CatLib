/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X6Lift
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.R18Check
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X5Check

/-! # The length-six path to X5 -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem R18.support : R18.table.Supported := by
  unfold R18.table R18.blocksD R18.blocksE
  apply Table.supported

theorem X5.support : X5.table.Supported := by
  unfold X5.table X5.blocksD X5.blocksE
  apply Table.supported

namespace System
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {G : C ⥤ C} {g : Vertical V G edge}
    (P : System g) [G.Additive] [G.Linear ℂ]

theorem depth_five : Carries g (P.κ 18) R18.table := by
  let := P.add 1
  let := P.add 14
  let := P.lin 14
  exact R18.stage.next P.basis P.depth_four P.forward R18.split R18.tests R18.source
    R18.support P.to18 (by decide +kernel)

theorem depth_six : Carries g (P.κ 4) X5.table := by
  let := P.add 18
  let := P.bAdd
  let := P.bLin
  exact X5.stage.next P.basis P.depth_five P.backward X5.split X5.tests X5.source
    X5.support P.to4 (by decide +kernel)

/-- The crossing of X5 on the chosen simple path, obtained by successive
compression of the elementary connection. -/
theorem x5 : HasBlocks g (P.κ 4) X5.D X5.E := by
  obtain ⟨h,c,eq⟩ := P.depth_six
  refine ⟨h,c,fun x y v z xv yz => ?_⟩
  rw [← X5.table_D xv yz,← X5.table_E xv yz]
  exact eq x y v z

end System
end CatLib.MoritaClassification.Horizontal
