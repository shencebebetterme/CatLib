module

public import CatLib.CategoryTheory.Linear.SemisimpleSewingRigid
public import CatLib.CategoryTheory.Linear.SemisimpleSewingTrace
public import CatLib.TensorCategory.Pivotal.CyclicWords
public import CatLib.TensorCategory.Pivotal.DiagramTraceCut
public import CatLib.TQFT.FramingProjector
public import CatLib.TQFT.FusionMoves
public import CatLib.TQFT.GaugeSphere
public import CatLib.TQFT.GaugeTorus
public import CatLib.TQFT.GradedBlocks
public import CatLib.TQFT.HandleChoices
public import CatLib.TQFT.KirbySlide
public import CatLib.TQFT.LensSurgery
public import CatLib.TQFT.LinkOrientation
public import CatLib.TQFT.MarkedBlocks
public import CatLib.TQFT.MonodromyTrace
public import CatLib.TQFT.PlanarInclusion
public import CatLib.TQFT.SeparatingSewing
public import CatLib.TQFT.TorusBasis
public import CatLib.TQFT.TorusConvention
public import CatLib.TQFT.TreeBlocks
public import CatLib.TQFT.TreeMoves

/-!
# Ribbon diagrams, surface blocks, surgery and finite gauge theory

`CatLib.TQFT.RibbonTangle.evaluate` interprets typed diagrams in a ribbon
category. The empty coupon signature gives the closed diagram value
`CatLib.TQFT.LinkDiagram.value`. For a guide to these declarations and
the scope of the algebraic surgery results, see `results.TQFT.RibbonDiagrams`.

`results.TQFT.SurfaceStates` covers categorical sewing, fusion trees and the
higher-genus Verlinde formula. `results.TQFT.FiniteGaugeTheory` covers the
untwisted finite path integral and its trace and vacuum calculations.
-/
