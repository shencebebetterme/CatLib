/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:43:40 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Orbit
public import CatLib.TwoCategory.Pointed.Blocks
public import CatLib.TwoCategory.Pointed.Rep.Induction
public import CatLib.Models.GradedVec.Twist.DoubleSimpleClasses
public import CatLib.Models.GradedVec.Twist.Gauge

/-! # The flux presentation of the higher twisted double

This is a left-module analogue of the blocks in Kong, Tian and Zhou,
§3.1.2 and Theorem 3.3 (https://arxiv.org/abs/1905.04644). They use
right modules. CatLib uses the same alternating insertion cochain and
left modules over the resulting twisted centralizer category. We compute
simple objects in a block and the braided category of the ordinary double
of its coefficients. A comparison of module conventions, the equivalence
with a completed center and the tensor product between blocks remain open.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory Bicategory
open scoped Classical
universe u v

/-- A finite computation may specify its own representatives. Bijectivity
prevents discarding a flux or counting one twice. -/
structure FluxTable (G : Type u) [Group G] (I : Type v) where
  rep : I → G
  complete : Function.Bijective (fun i => ConjClasses.mk (rep i))

variable {k G : Type u} [Field k] [Group G] {I : Type v}

def FluxTable.classes (r : FluxTable G I) : I ≃ ConjClasses G :=
  Equiv.ofBijective _ r.complete

/-- An arbitrary choice of representatives. -/
def canonical (G : Type u) [Group G] : FluxTable G (ConjClasses G) where
  rep := TwistedDouble.classRep
  complete := by simp; exact Function.bijective_id

/-- Every flux labels its own block for a commutative gauge group. -/
def abelian (B : Type u) [CommGroup B] : FluxTable B B where
  rep := id
  complete := ⟨fun _ _ h => isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h),
    ConjClasses.mk_surjective⟩

variable {π η : G → G → G → G → kˣ} (h : IsFourCocycle π)

/-- The linear monoidal category acting at flux `g`. -/
abbrev coefficient (g : G) := TwistedGradedVec (transgress π g) (transgress_cocycle h g)

/-- Objects, intertwiners and modifications at a chosen flux. -/
abbrev Sector (g : G) := Rep (transgress_cocycle h g)

/-- Centralizer presentation of the higher double, with a specified flux table. -/
abbrev HigherDouble (r : FluxTable G I) := Blocks (fun i => Sector h (r.rep i))

/-- Projection to a single twisted 2-representation is a strict 2-functor. -/
def evaluate (r : FluxTable G I) (i : I) :
    StrictPseudofunctor (HigherDouble h r) (Sector h (r.rep i)) :=
  Blocks.eval i

/-- The gauge from loop transgression equips the identity on underlying
graded spaces with a strong monoidal tensorator. -/
theorem coefficient_equivalence (d : IsFourCocycle η)
    (e : h.cohomologyClass = d.cohomologyClass) (g : G) :
    ∃ F : coefficient h g ≌ coefficient d g, Nonempty F.functor.Monoidal ∧ F.functor.Linear k :=
  TwistedGradedVec.equivalent_of_cohomologous _ _
    ((IsAssociatorCocycle.cohomologyClass_eq_iff _ _).mp (transgress_congr h d e g))

section Lines
variable (n : Normalized π) (g : G) [Fintype (Stab g)]

/-- The ordinary twisted double obtained after fixing one holonomy. -/
abbrev Lines := TwistedDouble.Rep (transgress_cocycle h g) (transgress_normalized n g)

/-- The center of the coefficient category is braided equivalent to
the representation category of the reduced double. -/
theorem line_equivalence :
    ∃ e : Center (coefficient h g) ≌ Lines h n g, e.functor.Linear k ∧
      Nonempty e.functor.Braided ∧ Nonempty e.inverse.Braided :=
  TwistedDouble.exists_braidedCenterEquivalence _ _

/-- A commuting pair and a projective irreducible of its joint centralizer
give a simple line in the reduced double. The second holonomy is taken
up to conjugation inside the first centralizer. -/
def lineClassification :
    (Σ c : ConjClasses (↥(Stab g)),
      ProjectiveIrrepClass (torus π g (TwistedDouble.classRep c))) ≃
        SimpleClass (Lines h n g) :=
  TwistedDouble.simpleClassification _ _

end Lines

section Sectors
variable [Finite G] [IsAlgClosed k] [CharZero k] {g : G} (H : Subgroup (Stab g))

/-- A subgroup can be realized as the stabilizer of a simple class in a
simple sector precisely when the restricted transgression vanishes. -/
theorem stabilizer_iff :
    (∃ (M : Sector h g) (_ : SimpleObject M) (i : SimpleClass M),
      letI := TwistedGradedVec.simpleAction _ (transgress_cocycle h g) M.carrier
      MulAction.stabilizer (↥(Stab g)) i = H) ↔
    ((transgress_cocycle h g).comap H.subtype).cohomologyClass = 0 := by
  rw [← exists_subgroupAlgebraCochain_iff (transgress_cocycle h g)]
  constructor
  · rintro ⟨M, e, i, rfl⟩
    obtain ⟨ψ, p, _⟩ := Rep.exists_induction _ M e i
    exact ⟨ψ, p⟩
  · rintro ⟨ψ, p⟩
    exact ⟨_, Rep.simple_induce _ H ψ p, Rep.basepoint _ H ψ p, Rep.stabilizer _ H ψ p⟩

/-- Scalar orbit constraints test exactly which stabilizers occur
in actual linear 2-representations. -/
theorem orbit_iff {s : I → G} {o : I} (base : s o = 1) :
    (∃ T : I → I → I → H → H → kˣ, Orbit.Coherent s π T) ↔
    ∃ (M : Sector h g) (_ : SimpleObject M) (i : SimpleClass M),
      letI := TwistedGradedVec.simpleAction _ (transgress_cocycle h g) M.carrier
      MulAction.stabilizer (↥(Stab g)) i = H := by
  rw [stabilizer_iff, Orbit.exists_iff base h, exists_subgroupAlgebraCochain_iff (transgress_cocycle h g)]

end Sectors
end CatLib.TwoCategory.Pointed
