/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:22:11 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.LocalEquivalence
public import CatLib.CategoryTheory.Bicategory.Whitehead

/-! # Equivariantization and de-equivariantization are inverse biequivalences

The inverse uses the actual fibers over the function algebra. On arrows
it agrees, up to a crossed tensor isomorphism, with base change. Passing
to equivalence classes recovers the correspondence of EGNO 8.24.3.

See Drinfeld–Gelaki–Nikshych–Ostrik, *On braided fusion categories I*,
and quantum-topology R670 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

universe v w u
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
  [NeZero (Fintype.card G : k)]

/-- De-equivariantization with the twisted-local grading on right modules. -/
def ungauging : Marked.{v,w} k G ⥤ᵖ Crossed.{v,w} k G :=
  Whitehead.inverse (gauging k G) (fun Y => Y.reduction.crossed) Marked.regauging

/-- The inverse pseudofunctor acts on arrows by the algebra comparison
induced from the marking, up to a monoidal equivariant isomorphism. -/
def ungaugingMapIso {X Y : Marked.{v,w} k G} (F : X ⟶ Y) :
    (ungauging k G).map F ≅ F.descend X.reduction Y.reduction :=
  Whitehead.inverseMapIso (gauging k G) (fun Y => Y.reduction.crossed) Marked.regauging
    F (F.descend X.reduction Y.reduction) (F.descentIso X.reduction Y.reduction)

/-- The original correspondence on crossed equivalence classes is induced
by the pseudofunctor on objects. -/
theorem correspondence_mk (X : Crossed.{v,w} k G) :
    correspondence k G (Quot.mk _ X) = Quot.mk _ ((gauging k G).obj X) := rfl

/-- On marked classes the inverse is induced by twisted-local descent. -/
theorem correspondence_symm_mk (Y : Marked.{v,w} k G) :
    (correspondence k G).symm (Quot.mk _ Y) = Quot.mk _ ((ungauging k G).obj Y) := rfl

/-- Gauging is a biequivalence with the specified de-equivariantization.
The two composites are equivalent to the identities by pseudonatural
transformations and invertible modifications. -/
theorem bicategoricalCorrespondence :
    TwoCategory.IsBiequivalence (gauging.{v,w} k G) ∧
    (∀ Y : Marked.{v,w} k G, Y.IsReduction (Quot.mk _ ((ungauging k G).obj Y))) ∧
    Nonempty (Bicategory.Equivalence (Pseudofunctor.id (Marked.{v,w} k G))
      ((ungauging k G).comp (gauging k G))) ∧
    Nonempty (Bicategory.Equivalence (Pseudofunctor.id (Crossed.{v,w} k G))
      ((gauging k G).comp (ungauging k G))) :=
  ⟨inferInstance, fun Y => ⟨Y.reduction, rfl⟩,
    Whitehead.inverse_equivalences (gauging k G) (fun Y => Y.reduction.crossed) Marked.regauging⟩

end CatLib.Gauging
