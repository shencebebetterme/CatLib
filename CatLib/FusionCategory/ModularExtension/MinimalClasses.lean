/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Minimality
public import CatLib.FusionCategory.NondegenerateBraided
public import CatLib.FusionCategory.ModularExtension.Basic
public import CatLib.TensorCategory.BraidedEquivalence.Over

@[expose] public section
open CatLib
/-! # Classes of minimal non-degenerate extensions -/

universe v u

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- A minimal non-degenerate extension of a braided `ℂ`-linear monoidal category `B`, with all
its data: a braided fusion category `M` over `ℂ` with trivial Müger centre and a braided
functor `ι : B ⥤ M` that is a minimal extension, so a `ℂ`-linear full embedding for which the
objects of `M` centralizing the image of the Müger centre of `B` are those of the image of `B`.
There is no dagger, twist or spherical structure: the unitary notion is
`CatLib.TensorCategory.ModularExtension`.

Convention: `B` may be any braided `ℂ`-linear monoidal category, a braided fusion category in the sources, for which the centralizer condition is the one that the objects centralizing the image of `B` are those of the image of its Müger centre; `M` lives in the universes of `B`.

See more: lan-kong-wen-modular-extensions p.14
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.2 -/
structure MinimalExtension (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] where
  X : NondegenerateBraidedFusion.{u,v,0} ℂ
  i : LinearBraidedEmbedding ℂ B X.C
  minimal : i.IsMinimal

namespace MinimalExtension
variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] (M : MinimalExtension B)

abbrev carrier := M.X.C

abbrev ι : B ⥤ M.carrier := M.i.F

instance : AdmitsFusion ℂ M.carrier := AdmitsFusion.ofExisting ℂ _

instance : M.ι.Full := M.i.ff.full

instance : M.ι.Faithful := M.i.ff.faithful

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The unbundled minimality criterion for the marked embedding. -/
theorem isMinimalExtension : IsMinimalExtension M.ι :=
  ⟨inferInstance, hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr M.X.nd,
   M.i.additive, M.i.linear, M.i.ff.full, M.i.ff.faithful, M.minimal⟩

/-- Choose duals on a target presented by a functor, keeping the marking and braiding. -/
noncomputable def ofFunctor {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] (F : B ⥤ D) [F.Braided]
    (h : IsMinimalExtension F) : MinimalExtension B := by
  let := h.isFusion
  let := (AdmitsMultitensor.hasDuals (k := ℂ) (C := D)).some
  let := AdmitsFusion.withDuals ℂ D
  let := BraidedFusionCategory.ofExisting ℂ D
  let := h.additive
  let := h.linear
  let := h.full
  let := h.faithful
  let X : NondegenerateBraidedFusion.{u,v,0} ℂ :=
    ⟨D, hasTrivialMugerCenter_iff_isMugerNondegenerate.mp h.hasTrivialMugerCenter⟩
  exact ⟨X, { F := F, ff := Functor.FullyFaithful.ofFullyFaithful F }, h.centralizer_map_mugerCenter⟩

/-- Change of ambient category by a braided equivalence preserving the marked copy of B. -/
def setoid (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] : Setoid (MinimalExtension B) where
  r M N := LinearBraidedEquivalence.Over ℂ M.ι N.ι
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

end MinimalExtension

/-- The set of equivalence classes of the minimal non-degenerate extensions of `B`: the
quotient of `CatLib.TensorCategory.MinimalExtension B` by the relation that makes `(M, ι)` and `(M', ι')`
equivalent when there are a `ℂ`-linear braided monoidal equivalence `F : M ⥤ M'` and a monoidal
natural isomorphism `ι ⋙ F ≅ ι'`, the relation `LinearBraidedEquivalence.Over ℂ`.

Convention: `B` may be any braided `ℂ`-linear monoidal category, a braided fusion category in the source; representatives live in the universes of `B`, and no unitarity is asked of them or of the equivalences, as in the source's non-unitary case.

See more: lan-kong-wen-modular-extensions p.15
See more: lan-kong-wen-modular-extensions p.14 -/
abbrev MinimalMext (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] : Type (max (u + 1) (v + 1)) :=
  Quotient (MinimalExtension.setoid B)

/-- Pass from a marked extension to its class over the same base. -/
def MinimalExtension.cls {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] (M : MinimalExtension B) : MinimalMext B :=
  Quotient.mk _ M

/-- Equality in the marked quotient retains the monoidal comparison. -/
theorem MinimalMext.mk_eq_iff {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] {M N : MinimalExtension B} :
    M.cls = N.cls ↔ LinearBraidedEquivalence.Over ℂ M.ι N.ι :=
  Quotient.eq

end CatLib.TensorCategory
