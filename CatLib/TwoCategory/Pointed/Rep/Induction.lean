/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:42:02 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Basic
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.FusionCategory.Pointed.GroupTheoretical
public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.Pointed.ModuleCosets
public import CatLib.TwoCategory.Modules.Simple

/-! # Subgroup induction and transitivity of simple 2-representations

Over an algebraically closed field of characteristic zero, a linearized
2-representation is simple precisely when its set of simple classes is
nonempty and transitive. Its presentation by a stabilizer and a
trivialization of the restricted associator is an equivalence of objects
in the module bicategory. See Ostrik, *Module categories over the Drinfeld
double of a finite group*, §3, and EGNO §§7.4, 7.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
universe u t

namespace Pointed.Rep
open GradedVec.SubgroupAlgebra
variable {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω

variable (M : Rep hω)
local instance actionAdditive (m : M) : (actionRight T m).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Simplicity in the bicategory detects transitivity on simples. The
nonemptiness clause excludes the zero module. -/
theorem simple_iff :
    letI := TwistedGradedVec.simpleAction ω hω M.carrier
    SimpleObject M ↔ Nonempty (SimpleClass M) ∧ MulAction.IsPretransitive G (SimpleClass M) :=
  (ModCat.simple_iff_indecomposable M).trans
    (and_congr_right fun _ => TwistedGradedVec.indecomposable_iff_pretransitive ω hω
      M.carrier M.semisimple)

/-- The induced 2-representation on right modules over the twisted
subgroup algebra `A = k_ψ[H]`. -/
def induce (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ) :
    Rep hω :=
  ModCat.ofAlgebra k (algebra H (Set.toFinite _) ψ hψ hω)
    (GroupTheoreticalCategory.separable hω H ψ hψ)

variable (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "A" => algebra H (Set.toFinite _) ψ hψ hω
local notation "I" => induce hω H ψ hψ

/-- The basepoint of the induced action is the regular right module. -/
def basepoint : SimpleClass (I) := by
  let := simple_regular H (Set.toFinite _) ψ hω hψ
  exact SimpleClass.of (RightModules.regular (A).X)

/-- Every admissible subgroup pair induces a simple object. -/
theorem simple_induce : SimpleObject (I) :=
  (ModCat.simple_iff_indecomposable (I)).mpr
    ⟨⟨basepoint hω H ψ hψ⟩, (semisimple_indecomposable hω H ψ hψ).2⟩

/-- The stabilizer recovers the input subgroup itself, before passing
to conjugacy classes. -/
theorem stabilizer :
    letI := TwistedGradedVec.simpleAction ω hω (I).carrier
    MulAction.stabilizer G (basepoint hω H ψ hψ) = H :=
  stabilizer_regular hω H ψ hψ

/-- A simple class in the induced category is labelled by a coset in `G/H`. -/
def cosets : (G ⧸ H) ≃ SimpleClass (I) := by
  let := TwistedGradedVec.simpleAction ω hω (I).carrier
  let e := TwistedGradedVec.cosetSimpleEquiv ω hω (I).semisimple
    (semisimple_indecomposable hω H ψ hψ).2 (basepoint hω H ψ hψ)
  rw [stabilizer hω H ψ hψ] at e
  exact e

/-- A chosen simple object `i` of a simple 2-representation reconstructs
an admissible cochain on its stabilizer and a bicategorical equivalence. -/
theorem exists_induction (s : SimpleObject M) (i : SimpleClass M) :
    letI := TwistedGradedVec.simpleAction ω hω M.carrier
    let S := MulAction.stabilizer G i
    ∃ (p : S → S → kˣ) (hp : IsSubgroupAlgebraCochain ω S p),
      Nonempty (Bicategory.Equivalence M (induce hω S p hp)) := by
  let := TwistedGradedVec.simpleAction ω hω M.carrier
  obtain ⟨p, hp, ⟨E⟩⟩ := TwistedGradedVec.exists_twistedSubgroupModuleEquivalence
    ω hω i M.semisimple ((ModCat.simple_iff_indecomposable M).mp s).2
  exact ⟨p, hp, ⟨ModCat.ofModuleEquivalence E⟩⟩

/-- Exhaustion by subgroup condensation, without a choice of simple
object in the input. -/
theorem exists_induced_of_simple (s : SimpleObject M) :
    ∃ (S : Subgroup G) (p : S → S → kˣ) (hp : IsSubgroupAlgebraCochain ω S p),
      Nonempty (Bicategory.Equivalence M (induce hω S p hp)) := by
  obtain ⟨i⟩ := ((ModCat.simple_iff_indecomposable M).mp s).1
  let := TwistedGradedVec.simpleAction ω hω M.carrier
  exact ⟨MulAction.stabilizer G i, exists_induction hω M s i⟩

variable (K : Subgroup G) (q : K → K → kˣ) (hq : IsSubgroupAlgebraCochain ω K q)

/-- Equivalent induced objects have conjugate subgroups. No converse
is asserted without matching the cochains. -/
theorem conjugate (e : Bicategory.Equivalence (I) (induce hω K q hq)) :
    ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom := by
  let := TwistedGradedVec.simpleAction ω hω (I).carrier
  let := TwistedGradedVec.simpleAction ω hω (induce hω K q hq).carrier
  obtain ⟨g, eq⟩ := TwistedGradedVec.exists_conjugate_stabilizers ω hω
    (induce hω K q hq).semisimple (semisimple_indecomposable hω K q hq).2
    (ModCat.toModuleEquivalence e) (basepoint hω H ψ hψ) (basepoint hω K q hq)
  exact ⟨g, (stabilizer hω K q hq).symm.trans (eq.trans
    (congrArg (fun S : Subgroup G => S.map (MulAut.conj g).toMonoidHom)
      (stabilizer hω H ψ hψ)))⟩

/-- Intertwiners between induced objects are bimodules. The equivalence
takes `P` to the relative tensor functor `m ↦ m ⊗_A P`. -/
def intertwiners :
    Bimod (A) (algebra K (Set.toFinite _) q hq hω) ≌ ((I) ⟶ induce hω K q hq) :=
  tensorByBimodule.bimoduleEquivalence k _ _

/-- Endomorphisms at the induced object recover the group-theoretical
category, in diagrammatic composition order. -/
def loops : GroupTheoreticalCategory hω H ψ hψ ≌ ((I) ⟶ (I)) :=
  intertwiners hω H ψ hψ H ψ hψ

instance loopsMonoidal : (loops hω H ψ hψ).functor.Monoidal :=
  inferInstanceAs (tensorByBimodule.bimoduleEquivalence k (A) (A)).functor.Monoidal

end Pointed.Rep
end CatLib.TwoCategory
