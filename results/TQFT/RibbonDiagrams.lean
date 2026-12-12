module

public import CatLib.TQFT

/-!
# Ribbon diagrams and link evaluation

The diagram category uses a presentation by local moves. The scalar
calculations at the end require extra hypotheses on the coefficient field
and the category. See also `results.Foundations.PivotalAndRibbon` for the trace API
and `results.Modular.ModularData` for modular conventions.
-/

open CatLib CatLib.TQFT

/-! ## Ordered boundary words and planar cuts

A wire changes parentheses without permuting labels. Reversing a word
dualizes its strands. A spherical trace permits the indicated changes of cut.
-/
#check TensorWord.rebracket
#check TensorWord.map_eq_compare
#check Word.reversal
#check Word.reversal_reverse
#check Word.mate_mate
#check rotateFormTriple_period
#check Planar.eval
#check Planar.eval_subst_congr
#check PivotalStructure.closeRight_dinatural
#check Planar.eval_changeCut
#check Planar.eval_changeExterior

/-! ## Semisimple sewing

Composition through all simple channels recovers `Hom(X,Y)`. Cutting a
seam uses the same factorization after moving a dual across the boundary.
-/
#check CatLib.Semisimple.compositionEquiv
#check CatLib.Semisimple.sewingEquiv
#check CatLib.Semisimple.sewingEquiv_natural
#check CatLib.Semisimple.tracePairing_isPerfPair
#check CatLib.Semisimple.inverseTraceTensor_eq_sum

/-! ## The presented ribbon category

A color map and arbitrary typed coupons extend to a strong braided
evaluation. An isomorphism on colors extends uniquely if it intertwines
the original coupons. Each positive curl changes framing by `+1`.
-/
#check RibbonDiagram
#check RibbonMove
#check FramedMove
#check RibbonTangle
#check Ribbons.ribbonCategory
#check RibbonTangle.braid
#check RibbonTangle.curl_positive
#check RibbonTangle.curl_negative
#check RibbonTangle.evaluate
#check RibbonTangle.evaluateBraided
#check RibbonTangle.evaluate_twist
#check Ribbons.planarInclusion_evaluate
#check Presented.compareColors
#check RibbonTangle.evaluate_spec
#check RibbonTangle.universal

/-! ## Closing ribbons

The value first lies in `End(𝟙_ C)`. In scalar coordinates the positive
double crossing gives `S i j`. Reversing one color gives `hopfLinkMatrix`.
-/
#check LinkDiagram
#check LinkDiagram.value
#check LinkDiagram.value_closure
#check LinkDiagram.value_split
#check LinkDiagram.value_mate
#check LinkDiagram.value_natural
#check LinkDiagram.value_substitute
#check LinkDiagram.reorient_twice
#check LinkDiagram.value_reorient
#check LinkDiagram.scalar_unknot
#check LinkDiagram.scalar_hopf
#check LinkDiagram.scalar_hopf_reversed
#check LinkDiagram.scalar_framedMeridian
#check RibbonStructure.trace_channels

/-! ## Genus one

The projective generators use the positive Hopf link and inverse twist.
The linear action for a center divides the Hopf value by the dimension
of the input category.
-/
#check LinkDiagram.projectiveS_entry
#check LinkDiagram.projectiveT_entry
#check LinkDiagram.centerS_entry

/-! ## Kirby colors and normalization

The formal color `Ω` has coefficients `dᵢ`. Stabilization evaluates the
new split component. The local slide applies to natural families with an
open boundary. The matrix slide theorem keeps the link value fixed
and accounts for the signature factor only.
-/
#check WeightedColors.extendEquiv
#check LinkDiagram.weighted
#check LinkDiagram.kirby
#check RibbonStructure.kirbyColor_fusion
#check RibbonStructure.weightedLoop_kirby
#check LinkDiagram.kirby_unknot
#check pivotal_slide
#check kirby_slide_context
#check LinkingMatrix.signature
#check LinkingMatrix.normalized_slide
#check LinkDiagram.normalized_positive
#check LinkDiagram.normalized_negative


/-! ## Split and lens surgery

The split-diagram law has factor `D`. Surgery on the `p`-framed unknot
computes the standard presentation of `L(p,1)`. In the center of a
spherical fusion category the positive-framing values are normalized
regular indicators and their least positive period is `FSexp(C)`.
Presentation independence for arbitrary surgery links remains separate.
-/
#check LinkDiagram.surgery
#check LinkDiagram.surgery_split
#check LinkDiagram.lens
#check LinkDiagram.lens_eq_sum
#check LinkDiagram.lens_zero
#check LinkDiagram.lens_one
#check LinkDiagram.lens_neg_one
#check LinkDiagram.lens_vacuum
#check LinkDiagram.centerLens_modularWord
#check LinkDiagram.centerLens_eq_regularIndicator
#check LinkDiagram.centerLens_neg
#check LinkDiagram.centerLens_eq_one_iff
#check LinkDiagram.centerLens_periodic_iff
#check LinkDiagram.centerLens_coprime
