/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Walk
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.R15Check
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X6Check

/-! # The length-four path to X6 -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem R15.support : R15.table.Supported := by
  unfold R15.table R15.blocksD R15.blocksE
  apply Table.supported

theorem X6.support : X6.table.Supported := by
  unfold X6.table X6.blocksD X6.blocksE
  apply Table.supported

namespace System
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {G : C ⥤ C} {g : Vertical V G edge}
    (P : System g) [G.Additive] [G.Linear ℂ]

theorem depth_three : Carries g (P.κ 15) R15.table := by
  let := P.add 2
  let := P.add 14
  let := P.lin 14
  exact R15.stage.next P.basis P.depth_two P.forward R15.split R15.tests R15.source
    R15.support P.to15 (by decide +kernel)

theorem depth_four : Carries g (P.κ 1) X6.table := by
  let := P.add 15
  let := P.bAdd
  let := P.bLin
  exact X6.stage.next P.basis P.depth_three P.backward X6.split X6.tests X6.source
    X6.support P.to1 (by decide +kernel)

/-- The crossing of X6, from the elementary connection and the lifting
property at the root. -/
theorem x6 : HasBlocks g (P.κ 1) X6.D X6.E := by
  obtain ⟨h,c,eq⟩ := P.depth_four
  refine ⟨h,c,fun x y v z xv yz => ?_⟩
  rw [← X6.table_D xv yz,← X6.table_E xv yz]
  exact eq x y v z

end System
end CatLib.MoritaClassification.Horizontal
