/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:00:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.MarkedRefinement
public import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedLimits

/-! # Compatibility of the two kinds of markings with quotient maps
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] {x : Fin n → K}
    {ι : Type*} {w : Fin n → ι} {Q R : Type} [Group Q] [Group R]
    {π : group k x (colorPerm w) →* Q} {q : stabilizer w →* Q}
    {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0} {m : ℕ}
    {L : IntermediateField k K} {y : Form n → Kˣ}
    {A : Layer m (units h hn) y L (flags h hn)}

theorem Generator.push {i Z c d b} (r : Generator A π i Z c d b) (j : Q →* R) :
    Generator A (j.comp π) i Z c d (j b) := by
  obtain ⟨g,u,v,t⟩ := r
  obtain ⟨a,e⟩ := isConj_iff.mp t
  exact ⟨g,u,v,isConj_iff.mpr ⟨j a,by simpa using congrArg j e⟩⟩

theorem Marks.push (r : Marks A π q) (j : Q →* R) :
    Marks A (j.comp π) (j.comp q) := by
  constructor
  · intro b s S e t i o
    exact (r.prescribed t i o).push j
  intro Z c d e i o
  obtain ⟨b,t,z⟩ := r.directions e i o
  exact ⟨b,t,z.push j⟩

def RealizedAt (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (π : group k x (colorPerm w) →* Q) (q : stabilizer w →* Q) : Prop :=
  ∃ (m : ℕ) (L : IntermediateField k K) (_ : Algebra (fieldOf k (units h hn)) L)
    (_ : IsScalarTower (fieldOf k (units h hn)) L K)
    (_ : FiniteDimensional (fieldOf k (units h hn)) L)
    (_ : IsGalois (fieldOf k (units h hn)) L) (y : Form n → Kˣ)
    (A : Layer m (units h hn) y L (flags h hn)), (m:K) ≠ 0 ∧ Through L π ∧ Marks A π q

theorem RealizedAt.push (r : RealizedAt h hn π q) (j : Q →* R) :
    RealizedAt h hn (j.comp π) (j.comp q) := by
  obtain ⟨m,L,a,t,f,g,y,A,ne,d,u⟩ := r
  refine ⟨m,L,a,t,f,g,y,A,ne,?_,u.push j⟩
  intro b v
  rw [MonoidHom.comp_apply,d b v,map_one]

def finiteMarks (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) [TopologicalSpace Q]
    (π : group k x (colorPerm w) →* Q) : Images.FiniteTests (stabilizer w) Q where
  good N a := RealizedAt h hn ((Images.project N).comp π) a
  mono {_ N} l _ r := r.push (QuotientGroup.map _ N.toSubgroup (MonoidHom.id Q) l)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
