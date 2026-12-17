/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:13:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Corrected

/-! # Scalar equivalences of fusion extensions

For fixed multiplication functors, the choices of coherent associator are
parametrized by `H³(G,kˣ)` up to scalar tensorators. Such tensorators give
actual graded tensor equivalences on the completed fusion categories.
See ENO, *Fusion categories and homotopy theory*, Theorem 8.9.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.GradedStructure.ExtensionData
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {H B : Type (u+1)}
  [Category.{u} H] [Preadditive H] [Linear k H] [Category.{u} B] [FusionCategory k B]
  {A : TensorReassociation H} {D : A.GradedStructure k G}
  (S : D.ExtensionData B) (j l : D.Correction)

/-- Varying the associator leaves objects and morphisms unchanged. -/
def change : S.Corrected j ⥤ S.Corrected l := 𝟭 H

instance : (S.change j l).Additive := inferInstanceAs (𝟭 H).Additive
instance : (S.change j l).Linear k := inferInstanceAs ((𝟭 H).Linear k)
instance : (S.change j l).IsEquivalence := inferInstanceAs (𝟭 H).IsEquivalence

/-- A strong monoidal equivalence over the identity with tensorator
`μ X Y = q(deg X, deg Y) • 𝟙`. Unit compatibility is included. -/
structure ScalarEquivalence where
  q : G → G → kˣ
  [tensor : (S.change j l).Monoidal]
  tensorator (X Y : S.Corrected j) :
    Functor.LaxMonoidal.μ (S.change j l) X Y = D.tensorator q X Y

/-- The scalar tensorator considered as an isomorphism of the original bifunctor. -/
def scalarIso (D : A.GradedStructure k G) (q : G → G → kˣ) (X Y : H) :
    A.tensor X Y ≅ A.tensor X Y := asIso (D.tensorator q X Y)

/-- A scalar tensorator satisfying the associativity square admits the
unique compatible unit comparison. -/
def scalarEquivalence (q : G → G → kˣ) (h : D.Intertwines j.val l.val q) :
    S.ScalarEquivalence j l where
  q := q
  tensor := (coreMonoidalOfAssociativity (S.change j l) (Iso.refl S.unit)
    (scalarIso (A := A) D q) (fun f g => D.tensorator_naturality q f g) (fun X Y Z => h X Y Z)).toMonoidal
  tensorator _ _ := rfl

variable {S j l}

/-- The scalar on any strong comparison intertwines the two associators. -/
theorem ScalarEquivalence.intertwines (e : S.ScalarEquivalence j l) :
    D.Intertwines j.val l.val e.q := by
  let := e.tensor
  intro X Y Z
  have p := Functor.LaxMonoidal.associativity (S.change j l) X Y Z
  rw [e.tensorator, e.tensorator, e.tensorator, e.tensorator] at p
  exact p

variable (S)

/-- Equality of the cohomology coordinates detects monoidal equivalence by
a scalar tensorator, without allowing permutations of the pieces. -/
theorem coordinate_eq_iff {ω : G → G → G → G → kˣ} (h : D.HasDefect ω)
    (j l r : D.Correction) :
    h.coordinate j l = h.coordinate j r ↔ Nonempty (S.ScalarEquivalence l r) := by
  rw [h.coordinate_eq_iff]
  exact ⟨fun ⟨q,e⟩ => ⟨S.scalarEquivalence l r q e⟩,
    fun ⟨e⟩ => ⟨e.q,e.intertwines⟩⟩

variable {S} [IsAlgClosed k] [Finite G]

/-- A scalar equivalence on the pieces realizes the source multiplication
in the target extension via singleton objects. -/
def ScalarEquivalence.realization (e : S.ScalarEquivalence j l) :
    (S.system j).Realization (S.system l).grading := by
  letI := e.tensor
  exact {
    functor := S.change j l ⋙ (S.system l).inclusion
    ff := Functor.FullyFaithful.ofFullyFaithful _
    generate := (S.system l).singletons.generate
    preserves := (S.system l).component }

/-- The induced equivalence on arbitrary objects of the two fusion extensions. -/
def ScalarEquivalence.extend (e : S.ScalarEquivalence j l) :
    (S.system j).grading.GradedEquivalence (S.system l).grading :=
  e.realization.extend

/-- Equal `H³` coordinates give a graded tensor equivalence on the completions. -/
def equivalenceOfCoordinateEq (S : D.ExtensionData B)
    {ω : G → G → G → G → kˣ} (h : D.HasDefect ω) (j l r : D.Correction)
    (e : h.coordinate j l = h.coordinate j r) :
    (S.system l).grading.GradedEquivalence (S.system r).grading :=
  ((S.coordinate_eq_iff h j l r).mp e).some.extend

end CatLib.TensorReassociation.GradedStructure.ExtensionData
