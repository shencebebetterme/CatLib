/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:19:33 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Cover.Symmetry
public import CatLib.TwoCategory.Pointed.Rep.Morita
public import CatLib.TwoCategory.Pointed.Graded.Rules

/-! # Full support and the connected stabilizer block

The covering group supplies an actual graded 2-vector space, with
homogeneous lines indexed by the fibre over each degree. In the
two-sided action of the cover there is a single orbit. We construct
the module bicategory of its twisted isotropy group, identify the
distinguished diagonal object there and compute its loops. This
construction does not assume a general theorem identifying that
block with internal bimodules in the completed graded 2-category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Resolution
open Pointed CategoryTheory Bicategory GradedTwoVect
universe u
variable {G k : Type u} [Group G] [Field k] {π : G → G → G → G → kˣ} (R : Resolution π)

/-- The fibre of `p` at `g` indexes the homogeneous lines of degree `g`. -/
abbrev Fibre (g : G) := {a : R.E // R.p a = g}

/-- The underlying graded object of the cover. -/
def graded : GradedTwoVect k G := ⟨fun g => TwoVect.graded k (R.Fibre g)⟩

/-- A lift of `g` identifies the corresponding fibre with the kernel. -/
def fibreEquiv (a : R.E) : R.p.ker ≃ R.Fibre (R.p a) where
  toFun x := ⟨x.val * a, by rw [map_mul, show R.p x.val = 1 from x.property, one_mul]⟩
  invFun x := ⟨x.val * a⁻¹, by
    change R.p _ = 1
    rw [map_mul, map_inv, x.property, mul_inv_cancel]⟩
  left_inv x := Subtype.ext (mul_inv_cancel_right x.val a)
  right_inv x := Subtype.ext (inv_mul_cancel_right x.val a)

theorem rank_fibre (g : G) : R.graded.rank g = Nat.card R.p.ker := by
  obtain ⟨a, rfl⟩ := R.onto g
  exact (TwoVect.rank_graded k _).trans (Nat.card_congr (R.fibreEquiv a).symm)

/-- The multiplication of homogeneous labels respects the grading. -/
def product {x y : G} (a : R.Fibre x) (b : R.Fibre y) : R.Fibre (x*y) :=
  ⟨a.val * b.val, by rw [map_mul, a.property, b.property]⟩

/-- Every homogeneous line is obtained in each possible factorization of
its degree, uniquely after fixing the first lift. -/
def translate {x : G} (a : R.Fibre x) (y : G) : R.Fibre y ≃ R.Fibre (x*y) where
  toFun := R.product a
  invFun c := ⟨a.val⁻¹ * c.val, by rw [map_mul, map_inv, a.property, c.property, inv_mul_cancel_left]⟩
  left_inv b := Subtype.ext (inv_mul_cancel_left a.val b.val)
  right_inv c := Subtype.ext (mul_inv_cancel_left a.val c.val)

theorem full_support [IsAlgClosed k] : Generates R.graded := by
  let := Finite.of_surjective _ R.onto
  exact (generates_iff _).mpr fun g => (R.rank_fibre g).symm ▸ Nat.card_pos

/-- The linear category of the identity block of the two-sided action. -/
abbrev coefficients := TwistedGradedVec R.ratio R.ratio_cocycle

/-- Its finite semisimple module categories, functors and transformations. -/
abbrev Block := Rep R.ratio_cocycle

variable [IsAlgClosed k] [CharZero k]

theorem connected : Connected R.Block := ModCat.connected k R.coefficients

/-- The regular diagonal boundary, realized by modules over a separable
subgroup algebra in the coefficient category. -/
def base : R.Block := Rep.induce R.ratio_cocycle _ _ R.diagonal_product

theorem simple_base : SimpleObject R.base :=
  Rep.simple_induce _ _ _ R.diagonal_product

/-- The diagonal boundary is supported on the kernel. -/
def labels : R.p.ker ≃ SimpleClass R.base :=
  R.kernelCosets.trans (Rep.cosets _ _ _ R.diagonal_product)

/-- Identify its simple classes with the simple lines in the neutral
fibre of the original graded object. -/
def neutral : SimpleClass R.base ≃ SimpleClass (R.graded.obj 1) :=
  R.labels.symm.trans (GradedVec.simpleClassEquiv k)

/-- The actual tensor category of loops is given by twisted
diagonal bimodules in the fibre product. -/
abbrev loops := Rep.loops R.ratio_cocycle _ _ R.diagonal_product

theorem generator : Generates R.base :=
  Rep.generates _ _ _ R.diagonal_product

/-- At the distinguished object, the comparison is locally an equivalence
without any assumption about completions. -/
theorem localComparison (M N : R.Block) :
    ((Comparison.pseudofunctor R.base k).mapFunctor M N).IsEquivalence :=
  Rep.locallyEquivalent _ _ _ R.diagonal_product M N

/-- The remaining splitting assumption upgrades local equivalences to a
biequivalence of the whole stabilizer block. -/
def reconstruction (s : IsCondensationComplete R.Block) :
    Biequivalence R.Block (ModCat.{u+1,u+1} k (EndMonoidal R.base)) :=
  Rep.reconstruction _ _ _ R.diagonal_product s

/-- Simultaneously obtain an untwisted surjective monoidal presentation,
a generator of the graded bicategory and a connected isotropy block
with a simple diagonal generator. -/
theorem reduction [Finite G] (M : Pentagon.Model G kˣ) :
    ∃ T : Resolution M.scalar,
      Nonempty (Pentagon.Gauge (Pentagon.Model.trivial T.E kˣ) M T.p) ∧
      Generates T.graded ∧ Connected T.Block ∧ SimpleObject T.base ∧ Generates T.base := by
  obtain ⟨T, h, _⟩ := presentation M
  exact ⟨T, h, T.full_support, T.connected, T.simple_base, T.generator⟩

end CatLib.TwoCategory.Structural.Resolution
