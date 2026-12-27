/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TemperleyLieb.Annular.LowestWeight
public import CatLib.TemperleyLieb.Annular.CellModule

@[expose] public section
namespace CatLib

/-!
# Hilbert representations of the affine Temperley–Lieb category

The morphisms of the shaded affine Temperley–Lieb category are the combinations of shaded annular
diagrams up to isotopies that fix both boundary circles. So a whole turn of a circle is not the
identity; in a Hilbert representation it acts as a unitary operator. The representations in which
it acts as the identity are those of the annular category, `AnnularTL.ShadedRep`.

## Main definitions

* `AnnularTL.AffineHilbertRep`: Hilbert representations of the shaded affine category.
* `AnnularTL.DiagramRep.IsIrreducible`, `AnnularTL.DiagramRep.UnitarilyEquivalent`.
* `AnnularTL.AffineHilbertRep.HasInvariant`: the lowest weight and the scalar by which the
  rotation or the double loop acts there.
* `AnnularTL.CarriesPositiveCellForm`: the cell modules `W_{t,z}` carry a positive semidefinite
  invariant form.
-/

universe u v

namespace AnnularTL

/-- A Hilbert representation, at loop value `δ`, of the shaded affine Temperley–Lieb category: a
Hilbert space for each boundary circle and a bounded operator for each shaded annular diagram, up
to isotopy fixing both circles, such that the radial diagram acts as the identity, the product of
two diagrams is `δ` to the number of erased circles times their composite, and the reflected
diagram acts as the adjoint. These are the linear functors from the category to Hilbert spaces that
take reflection to adjoints. A whole turn of
a circle may act as any unitary operator; the representations in which diagrams that differ by whole
turns act alike are, up to unitary equivalence, those of the annular category, `AnnularTL.ShadedRep`
(`AnnularTL.DiagramRep.exists_annular_iff`).

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2: representations of the category of affine diagrams)
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2)
Convention: given by values on diagrams, extended linearly; the objects are the shaded boundaries `0⁺`, `0⁻` and `[k]`, `1 ≤ k`, so the number of points on a circle is even. -/
abbrev AffineHilbertRep (δ : ℝ) := DiagramRep.{u} ShadedObj.size Diagram.IsShaded δ

namespace AffineHilbertRep

variable {δ : ℝ}

/-- The invariant of a Hilbert representation of the affine category. An irreducible representation
has exactly one, and it determines the representation up to unitary equivalence:
`AnnularTL.DiagramRep.IsIrreducible.existsUnique_hasInvariant`,
`AnnularTL.DiagramRep.IsIrreducible.unitarilyEquivalent_iff`. For `rotation k ω`: the spaces
at the circles with fewer than `2k` points are zero, the one at `[k]` is not, and the rotation by
two marked points multiplies it by `ω`. For `loop t`: an empty circle has a nonzero space, `t` is
positive and both double loops act as `t`. For `shading s`: both double loops act as zero, the space
at that empty circle is nonzero and the other one is zero.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: the parameter `t` of `loop t` is the scalar of two concentric loops. -/
def HasInvariant (V : AffineHilbertRep.{u} δ) : Invariant → Prop
  | .rotation k ω => (∀ x : ShadedObj, x.weight < k → Subsingleton (V.space x)) ∧
      Nontrivial (V.space (.marked k)) ∧ ∀ v, V.map (ShadedDiagram.rho k) v = ω • v
  | .loop t => (∃ s, Nontrivial (V.space (.empty s))) ∧ 0 < t ∧
      ∀ s v, V.map (ShadedDiagram.doubleLoop s) v = (t : ℂ) • v
  | .shading s => Nontrivial (V.space (.empty s)) ∧ Subsingleton (V.space (.empty !s)) ∧
      ∀ s' v, V.map (ShadedDiagram.doubleLoop s') v = 0

end AffineHilbertRep

/-- The cell modules `W_{t,z}(n)` of Graham and Lehrer carry a positive semidefinite invariant form
at loop value `δ`: a family of sesquilinear forms, conjugate linear in the first variable, for which
the reflected diagram is adjoint to the diagram and which takes the value `1` on the class of the
radial diagram, the generator.  There is one such form at most (`AnnularTL.eq_canonicalForm`), the
form of Graham and Lehrer, for which the product of two diagrams `D`, `D'` is the coefficient of
`D* ∘ D'` at the generator: `AnnularTL.carriesPositiveCellForm_iff_grahamLehrer`.  It is the same
to say that the Hilbert module exists, the quotient of the cell modules by the null vectors:
`AnnularTL.carriesPositiveCellForm_iff_exists_quotient` and, for `t = 0`,
`AnnularTL.carriesPositiveCellForm_zero_iff_exists_quotient`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2)
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: the form is normalised at the generator, so that the zero form does not count; the cell modules are those without shading, which for `t = 2k` and `z ^ 2 = ω` are the modules `V^{k,ω}` of Jones and Reznikoff, and for `t = 0` and `z + z⁻¹ = μ` the modules `V^μ`. -/
def CarriesPositiveCellForm (t : ℕ) (z : ℂˣ) (δ : ℝ) : Prop :=
  ∃ B : ∀ n, CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ,
    (∀ (n p : ℕ) (a : Diagram n p) (v : CellModule t z n) (w : CellModule t z p),
      B p (CellModule.act δ z a v) w = B n v (CellModule.act δ z a.adjoint w)) ∧
    (∀ n v, 0 ≤ (B n v v).re ∧ (B n v v).im = 0) ∧
    B t (CellModule.value z (Diagram.id t)) (CellModule.value z (Diagram.id t)) = 1

end AnnularTL
