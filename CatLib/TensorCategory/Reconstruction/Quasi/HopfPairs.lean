/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:50:00 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.TensorCategory.Reconstruction.Quasi.Classification

/-! # The two sets of classes in EGNO 5.13.7

The tensor category comes with a witness that a quasi-fiber functor exists.
Its equivalence relation only asks for a linear monoidal equivalence. The
uniqueness result in 5.12.8 identifies the underlying functors automatically.

On the algebra side we retain existence of an invertible antipode and use
the same gauge relation as for quasi-bialgebras. A particular quasi-antipode
is not part of the classification.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe w

/-- A finite tensor category admitting a quasi-fiber functor. -/
structure QuasiFiberTensorCategory (k : Type w) [Field k] extends QuasiFiberPair k where
  [rigid : RigidCategory C]

/-- A finite-dimensional quasi-bialgebra admitting a bijective quasi-antipode. -/
structure FiniteQuasiHopfAlgebra (k : Type w) [Field k] extends FiniteQuasiBialgebra k where
  isQuasiHopf : Q.IsQuasiHopf

namespace QuasiFiberTensorCategory

attribute [instance] rigid
variable {k : Type w} [Field k]

instance tensorCategory (P : QuasiFiberTensorCategory k) : IsTensorCategory k P.C where
  unit_scalars := RingCategory.unit_scalars (k := k)

/-- Any quasi-fiber functor on a finite tensor category gives a representative.
Exercise 5.12.3 supplies the normalization of its tensor comparisons. -/
def ofQuasiFiber {C : Type (w + 1)} [Category.{w} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [IsTensorCategory k C]
    [FiniteAbelianCategory k C] {F : C ⥤ ModuleCat.{w} k} (J : QuasiFiberStructure k F) :
    QuasiFiberTensorCategory k where
  toQuasiFiberPair := QuasiFiberPair.ofQuasiFiber J
  rigid := inferInstanceAs (RigidCategory C)

/-- Equivalence ignores the choices of both functors to vector spaces. -/
def equivalent (P R : QuasiFiberTensorCategory k) : Prop :=
  ∃ e : P.C ≌ R.C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal

/-- A linear monoidal equivalence identifies the underlying functors by
uniqueness of the quasi-fiber functor on the source category. -/
theorem equivalent_iff (P R : QuasiFiberTensorCategory k) :
    equivalent P R ↔ P.toQuasiFiberPair ≈ R.toQuasiFiberPair := by
  constructor
  · rintro ⟨e, l, ⟨m⟩⟩
    exact ⟨e, l, ⟨m⟩, P.J.nonempty_iso (R.J.precomp e)⟩
  · rintro ⟨e, l, m, _⟩
    exact ⟨e, l, m⟩

instance : Setoid (QuasiFiberTensorCategory k) where
  r := equivalent
  iseqv := {
    refl P := (equivalent_iff P P).mpr (Setoid.refl _)
    symm := fun {P R} h => (equivalent_iff R P).mpr (Setoid.symm ((equivalent_iff P R).mp h))
    trans := fun {P R T} h g => (equivalent_iff P T).mpr
      (Setoid.trans ((equivalent_iff P R).mp h) ((equivalent_iff R T).mp g)) }

/-- Tensor equivalence classes of finite tensor categories admitting a quasi-fiber functor. -/
abbrev Classes (k : Type w) [Field k] :=
  Quotient (inferInstance : Setoid (QuasiFiberTensorCategory k))

end QuasiFiberTensorCategory

namespace FiniteQuasiHopfAlgebra
variable {k : Type w} [Field k]

instance : Setoid (FiniteQuasiHopfAlgebra k) :=
  Setoid.comap toFiniteQuasiBialgebra inferInstance

/-- Classes up to twists and isomorphisms of the underlying quasi-bialgebras. -/
abbrev Classes (k : Type w) [Field k] :=
  Quotient (inferInstance : Setoid (FiniteQuasiHopfAlgebra k))

/-- The pair of dual actions obtained from any choice of bijective antipode. -/
def representations (A : FiniteQuasiHopfAlgebra k) : QuasiFiberTensorCategory k where
  toQuasiFiberPair := A.toFiniteQuasiBialgebra.representations
  rigid := A.isQuasiHopf.choose.rigidCategory A.isQuasiHopf.choose_spec

theorem class_eq_iff (A B : FiniteQuasiHopfAlgebra k) :
    (⟦A⟧ : Classes k) = ⟦B⟧ ↔ Nonempty (A.Q.GaugeEquiv B.Q) :=
  Quotient.eq

theorem equivalent_iff (A B : FiniteQuasiHopfAlgebra k) :
    A ≈ B ↔ A.representations ≈ B.representations :=
  A.Q.gauge_iff_tensorEquivalent B.Q A.isQuasiHopf

theorem representations_congr {A B : FiniteQuasiHopfAlgebra k} (h : A ≈ B) :
    A.representations ≈ B.representations :=
  (equivalent_iff A B).mp h

end FiniteQuasiHopfAlgebra

namespace QuasiFiberTensorCategory
variable {k : Type w} [Field k]

/-- Restrict EGNO 5.12.7 to the rigid and quasi-Hopf cases. Its only additional
input is the existence of a bijective quasi-antipode in the forward direction. -/
def classificationOfAntipode
    (h : ∀ P : QuasiFiberTensorCategory k, P.endQuasiBialgebra.Q.IsQuasiHopf) :
    Classes k ≃ FiniteQuasiHopfAlgebra.Classes k where
  toFun := Quotient.map (fun P => (⟨P.endQuasiBialgebra, h P⟩ : FiniteQuasiHopfAlgebra k))
    (fun P R he => QuasiFiberPair.endQuasiBialgebra_congr ((equivalent_iff P R).mp he))
  invFun := Quotient.map FiniteQuasiHopfAlgebra.representations
    (fun _ _ => FiniteQuasiHopfAlgebra.representations_congr)
  left_inv := Quotient.ind fun P => Quotient.sound
    ((equivalent_iff _ _).mpr P.toQuasiFiberPair.representations_endQuasiBialgebra)
  right_inv := Quotient.ind fun A => Quotient.sound
    A.toFiniteQuasiBialgebra.endQuasiBialgebra_representations

end QuasiFiberTensorCategory
end CatLib
