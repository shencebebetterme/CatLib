/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:06:27 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Gauge
public import CatLib.FusionCategory.FSymbol.Reindex
public import CatLib.FusionCategory.FSymbol.Transport
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Fusion categories in a parametrized trivalent basis

A normal form records a generating unital realization whose associator
belongs to a prescribed family. Equal parameters give equivalences
preserving all labels. A diagonal entry on a generator cube is invariant
even under equivalences which permute the labels.
-/

@[expose] public section
noncomputable section
namespace FSymbol
open CategoryTheory MonoidalCategory CatLib TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

structure NormalForm (k : Type*) [Field k] {S I : Type*} [Fintype S]
    (N : S → S → S → Prop) (e : S) (family : I → S → S → S → S → S → S → k)
    (C : Type*) [Category* C] [FusionCategory k C] where
  basis : Realization k C N
  unit : 𝟙_ C ≅ basis.X e
  unital : basis.IsUnital e unit
  generates : basis.Generates
  parameter : I
  assoc : basis.fSymbol = family parameter

namespace NormalForm

variable {k S I : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {e : S} {family : I → S → S → S → S → S → S → k}
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

/-- Rescaling fixes the generating objects and their identification of the unit. -/
def ofGauge (P : Realization k C N) {ε : 𝟙_ C ≅ P.X e} (u : P.IsUnital e ε)
    (p : P.Generates) (z : I) {g : S → S → S → kˣ} (hg : UnitalGauge e g)
    (eq : gauge g P.fSymbol = family z) : NormalForm k N e family C :=
  ⟨P.rescale g,ε,u.rescale P hg,p.rescale g,z,(P.rescale_fSymbol g).trans eq⟩

variable (P : NormalForm k N e family C) (Q : NormalForm k N e family D)

/-- A generator cube detects a parameter independently of the chosen bases. -/
theorem map_cube (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] [F.Faithful]
    (f : Equiv.Perm S) (h : ∀ a b c, N a b c ↔ N (f a) (f b) (f c))
    (i : ∀ a, Nonempty (F.obj (P.basis.X a) ≅ Q.basis.X (f a))) (a d : S) :
    family P.parameter a a a d a a =
      family Q.parameter (f a) (f a) (f a) (f d) (f a) (f a) := by
  obtain ⟨g,w⟩ := P.basis.exists_gauge (Q.basis.reindex f h) F (fun s => (i s).some)
  rw [← P.assoc,w,gauge_cube,← Q.assoc]
  rfl

theorem tensor_equivalence (eq : P.parameter = Q.parameter) :
    ∃ E : C ≌ D, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ a, Nonempty (E.functor.obj (P.basis.X a) ≅ Q.basis.X a) :=
  P.basis.tensor_equivalence Q.basis (by rw [P.assoc,Q.assoc,eq])
    P.unital Q.unital P.generates Q.generates

theorem tensor (eq : P.parameter = Q.parameter) :
    IsTensorEquivalent k C D := by
  obtain ⟨E,l,⟨m⟩,_⟩ := P.tensor_equivalence Q eq
  exact (isTensorEquivalent_iff _ _ _).mpr
    ⟨E,m,Functor.additive_of_preserves_binary_products E.functor,l⟩

end NormalForm
end FSymbol
