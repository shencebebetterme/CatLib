module

public import CatLib.CategoryTheory.Linear.SemisimpleSewingRigid
public import CatLib.CategoryTheory.Linear.SemisimpleSewingTrace
public import CatLib.TensorCategory.Pivotal.CyclicWords
public import CatLib.TensorCategory.Pivotal.DiagramTraceCut
public import CatLib.TQFT.FramingProjector
public import CatLib.TQFT.KirbySlide
public import CatLib.TQFT.PlanarInclusion
public import CatLib.TQFT.LinkOrientation
public import CatLib.TQFT.TorusConvention

/-!
# Ribbon diagrams, sewing and surgery calculations

`CatLib.TQFT.RibbonTangle.evaluate` interprets typed diagrams in a ribbon
category. The empty coupon signature gives the closed diagram value
`CatLib.TQFT.LinkDiagram.value`. For a guide to these declarations and
the scope of the algebraic surgery results, see `results.RibbonDiagrams`.
-/
