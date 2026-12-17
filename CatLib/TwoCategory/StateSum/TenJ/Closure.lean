/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:46:06 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Expansion
public import CatLib.TwoCategory.StateSum.Pivotal.Automatic

/-! # Distinguishing the two trace comparisons in Douglas–Reutter

The source and target expressions for a fixed trace agree by Proposition
2.2.9 and the corresponding front computation in the pivotal setting.
Definition 2.3.2 imposes a different equality, between front and back.
The present surface data retain only part of Definition 2.2.4. We keep
the comparisons separate and reduce all four closures to simple tests.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
open scoped Classical
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    (S : Surface G)

namespace Surface

/-- Change the cut from the source to the target, without changing
which side of the surface is visible. -/
def CutIndependent : Prop :=
  ∀ {X Y : B} {f : X ⟶ Y} (a : f ⟶ f),
    S.front a = S.frontCap a ∧ S.back a = S.backCap a

/-- The cut condition of the state sum is the circularity used in
the pivotal calculus. -/
theorem cutIndependent_iff : S.CutIndependent ↔ S.Circular :=
  ⟨fun h => ⟨fun u => (h u).1, fun u => (h u).2⟩,
    fun c _ _ _ u => ⟨c.front_eq u, c.back_eq u⟩⟩

/-- Sphericality compares sides. Agreement of the source and target
evaluations is the other condition needed to compare all four. -/
theorem fourClosures_iff_spherical_and_cut :
    S.FourClosures ↔ S.Spherical ∧ S.CutIndependent :=
  ⟨fun h => ⟨h.spherical, S.cutIndependent_iff.mpr h.circular⟩,
    fun h => (S.cutIndependent_iff.mp h.2).fourClosures h.1⟩

/-- The four evaluations use either a source cup or a target cap. -/
inductive Closure
  | frontCup | backCup | frontCap | backCap

/-- Close an endomorphism using the indicated choice of side and cut. -/
def evaluate {X Y : B} {f : X ⟶ Y} (a : f ⟶ f) : Closure → (𝟙 G.unit ⟶ 𝟙 G.unit)
  | .frontCup => S.front a
  | .backCup => S.back a
  | .frontCap => S.frontCap a
  | .backCap => S.backCap a

theorem evaluate_eq (h : S.FourClosures) {X Y : B} {f : X ⟶ Y} (a : f ⟶ f) (c : Closure) :
    S.evaluate a c = S.front a := by
  cases c
  · rfl
  · exact (h a).1.symm
  · exact (h a).2.1.symm
  · exact (h a).2.2.symm

variable {k : Type t} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [FiniteSemisimple k B] [SimpleObject G.unit]

include S in
/-- With finite semisimplicity the surface and tensor data imply fusion.
No spherical trace comparison is used here. -/
theorem isFusion (lin : TensorLinear k G) : IsFusion k G :=
  ⟨⟨inferInstance,lin,S.hasDuals⟩,inferInstance⟩

end Surface

namespace TenJ
set_option backward.isDefEq.respectTransparency false
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
    (k : Type t) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [SimpleObject G.unit]
    (lin : TensorLinear k G)

section
variable [LocallyFiniteSemisimple k B] (N : Network G ι σ)

/-- The complete action with a choice among all four traces for each
simplex. The two tetrahedral legs are dual for the front trace. -/
def Network.actionAt {κ : ι → Type*} (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos)
    (c : σ → Surface.Closure) (a : ∀ i, κ i) : k :=
  N.actionWith k S lin b (fun u w => S.evaluate w (c u)) a

omit [Fintype ι] in
theorem Network.actionAt_eq (h : S.FourClosures)
    {κ : ι → Type*} (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos)
    (c : σ → Surface.Closure) (a : ∀ i, κ i) :
    N.actionAt S k lin b c a = N.completeAction k S lin b (fun _ => false) a := by
  simp only [actionAt, completeAction, S.evaluate_eq h, Bool.false_eq_true, ↓reduceIte]
end

variable [CharZero k] [FinitePresemisimple k B] {E : Type*} {T : E × E × E → Type*}
    [Fintype E] [∀ a, Fintype (T a)] (K : Geometry T ι σ)

/-- Simple identity tests suffice for an expansion with an arbitrary
cut and side chosen separately at every labelled simplex. -/
theorem Geometry.partition_four_closures
    (test : ∀ {X Y : B} (f : X ⟶ Y) [Simple f],
      S.front (𝟙 f) = S.back (𝟙 f) ∧ S.front (𝟙 f) = S.frontCap (𝟙 f) ∧
        S.front (𝟙 f) = S.backCap (𝟙 f))
    {κ : Coloring G T → ι → Type*} [∀ c i, Fintype (κ c i)]
    (b : ∀ c i, Module.Basis (κ c i) k ((K.network G c.1 c.2).tetra i).Pos)
    (cut : Coloring G T → σ → Surface.Closure) :
    letI := colorFintype k G T
    K.partition k S lin = ∑ c : Coloring G T, ∑ a : ∀ i, κ c i,
      K.weight k S lin c.1 c.2 * (K.network G c.1 c.2).actionAt S k lin (b c) (cut c) a := by
  let := colorFintype k G T
  have all : S.FourClosures := (S.fourClosures_iff k lin).mpr test
  rw [K.partition_expansion k S lin all.spherical b (fun _ _ => false)]
  simp only [Network.actionAt_eq S k lin _ all]

/-- A pivotal prefusion input computes the normalized sum with arbitrary
local cuts. Even the basis indices of the complete state may enter the
choice of cut. The circular, adjoint and nesting laws imply sphericality. -/
theorem Geometry.partition_pivotal (t : S.PivotalTraceData)
    {κ : Coloring G T → ι → Type*} [∀ c i, Fintype (κ c i)]
    (b : ∀ c i, Module.Basis (κ c i) k ((K.network G c.1 c.2).tetra i).Pos)
    (cut : ∀ c : Coloring G T, (∀ i, κ c i) → σ → Surface.Closure) :
    letI := colorFintype k G T
    K.partition k S lin = ∑ c : Coloring G T, ∑ a : ∀ i, κ c i,
      K.weight k S lin c.1 c.2 * (K.network G c.1 c.2).actionAt S k lin (b c) (cut c a) a := by
  let := colorFintype k G T
  have all : S.FourClosures := (S.isPrefusion lin).fourClosures t
  rw [K.partition_expansion k S lin all.spherical b (fun _ _ => false)]
  simp only [Network.actionAt_eq S k lin _ all]

end TenJ
end CatLib.TwoCategory.StateSum
