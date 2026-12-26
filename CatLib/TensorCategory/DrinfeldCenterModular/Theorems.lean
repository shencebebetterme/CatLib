/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Proof that the Drinfeld centre of a spherical fusion category is modular.
-/
public import CatLib.TensorCategory.Center.FusionPivotal.Properties
public import CatLib.TensorCategory.SphericalDimNeZero.Properties
public import CatLib.TensorCategory.Center.Fusion.Properties

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The Drinfeld centre of a spherical fusion category is modular: proof

The theorem `CatLib.TensorCategory.isModular_drinfeldCenter_proved` is assembled from results on the centre
of a spherical fusion category of non-zero dimension: the centre is a fusion category, its
Müger centre is trivial, and the pivotal isomorphisms of the category are a spherical pivotal
structure of the centre. In characteristic zero the dimension of a fusion category is not zero,
and a braided spherical fusion category with a trivial Müger centre is modular.
-/

open CatLib.ChosenPivotal (pivotalIso pivotalIso_naturality)

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

/-- The Drinfeld centre of a spherical fusion category over an algebraically closed field of
characteristic zero has an additive and a linear structure inherited from the category; with
every such pair of structures it is semisimple with finitely many classes of simple objects,
braided by its half-braidings, spherical for the pivotal structure lying over that of the
category, and modular.

Route: the sources quote Müger's Theorem 1.2, which assumes `dim C ≠ 0`. Semisimplicity of the
centre (his Theorem 3.16) and the finiteness of its classes of simple objects (his Subsection 4.2)
are `CatLib.TensorCategory.DrinfeldCenter.isFusion_of_isFusion`, and the spherical pivotal structure of the
centre lying over that of the category (his Proposition 3.9) is
`CatLib.TensorCategory.DrinfeldCenter.inducedPivotal` with `CatLib.TensorCategory.DrinfeldCenter.instIsSpherical`.

Departure: finiteness is not obtained as in his Subsection 4.2, from the fully faithful tensor
functor `F` from the centre to his category `B`, but from the induction to the centre, since every
non-zero object of the centre receives a non-zero morphism from the induction of one of the finitely
many simple objects of the category; modularity is not obtained as in his Section 5, from the
invertibility of the S-matrix through the tube algebra (Proposition 5.10), but from the triviality
of the Müger centre of the centre, `CatLib.TensorCategory.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`, by
his criterion Corollary 7.11 in the form
`CatLib.TensorCategory.isModular_pivotalTwist_of_hasTrivialMugerCenter`; and `dim C ≠ 0` is proved, as
`ChosenPivotal.categoryDim_out_ne_zero`, from the theorem of Etingof, Nikshych and
Ostrik that the dimension of a fusion category over a field of characteristic zero is not zero. The
additive and the linear structure of the centre, which the sources take for granted, are fixed by
`CatLib.TensorCategory.DrinfeldCenter.IsInherited`: the structure under which the lemmas above are proved is
inherited, by `CatLib.TensorCategory.DrinfeldCenter.isInherited`, and every inherited pair of structures is that
one, by `CatLib.TensorCategory.DrinfeldCenter.IsInherited.preadditive_eq` and
`CatLib.TensorCategory.DrinfeldCenter.IsInherited.linear_eq`. The duals of the centre are those of
`CatLib.TensorCategory.DrinfeldCenter.instRigidCategory`. -/
theorem isModular_drinfeldCenter_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalStructure C]
    [TraceSpherical C] [AdmitsFusion k C] :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          (HasSimpleBiproducts (DrinfeldCenter C) ∧ Finite (SimpleClass (DrinfeldCenter C))) ∧
            (∀ X Y : DrinfeldCenter C, (DrinfeldCenter.forget C).map (β_ X Y).hom =
              (DrinfeldCenter.halfBraiding X ((DrinfeldCenter.forget C).obj Y)).hom) ∧
            ∃ _ : PivotalStructure (DrinfeldCenter C),
              (∀ X : DrinfeldCenter C,
                (DrinfeldCenter.forget C).map (ChosenPivotal.pivotalIso X).hom =
                  (ChosenPivotal.pivotalIso ((DrinfeldCenter.forget C).obj X)).hom) ∧
              TraceSpherical (DrinfeldCenter C) ∧
                IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := by
  refine ⟨⟨DrinfeldCenter.instPreadditive, DrinfeldCenter.instLinear k,
    DrinfeldCenter.isInherited k C⟩, fun {P} {L} h => ?_⟩
  obtain rfl : P = DrinfeldCenter.instPreadditive := h.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear k := h.linear_eq
  have hdim : ChosenPivotal.categoryDim k (fun a : SimpleClass C => a.rep) ≠ 0 :=
    ChosenPivotal.categoryDim_out_ne_zero k
  have hZ : AdmitsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k inferInstance hdim
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (DrinfeldCenter C))
  refine ⟨⟨inferInstance, SimpleClass.finite_of_admits k (DrinfeldCenter C)⟩,
    DrinfeldCenter.forget_map_braiding_hom, DrinfeldCenter.inducedPivotal C,
    DrinfeldCenter.forget_map_pivotalIso_hom,
    DrinfeldCenter.instIsSpherical, ?_⟩
  exact isModular_pivotalTwist_of_hasTrivialMugerCenter k
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance)

end CatLib.TensorCategory
