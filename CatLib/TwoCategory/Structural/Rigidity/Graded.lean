/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:26:53 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Extension
public import CatLib.TwoCategory.Structural.Rigidity.Rank

/-! # Faithful group gradings of the scalar skeleton

Given an exact sequence `G → H → Q`, each Q-degree is a full copy
of the neutral bicategory, and multiplication by a chosen vertex
identifies any two components. Every vertex in degree `qr` is literally
a tensor of a vertex of degree `q` and one of degree `r`. The grading
of scalar skeletons forgets sums and condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

open CategoryTheory
open scoped Bicategory
universe u

/-- A fixed extension of grading groups. A section is not required. -/
structure Sequence {G H Q : Type*} [Group G] [Group H] [Group Q]
    (i : G →* H) (p : H →* Q) : Prop where
  inj : Function.Injective i
  onto : Function.Surjective p
  exact : i.range = p.ker

namespace Sequence

variable {G H Q A : Type*} [Group G] [Group H] [Group Q] [CommGroup A]
  {i : G →* H} {p : H →* Q} (s : Sequence i p)

/-- The labels of one homogeneous component. -/
abbrev Sector (p : H →* Q) (q : Q) := {x : H // p x = q}

/-- The full inclusion of the corresponding scalar bicategory. -/
def embed (A : Type*) [CommGroup A] (p : H →* Q) (q : Q) :
    Vertex (Sector p q) A ⥤ᵖ Vertex H A := relabel A Subtype.val

theorem embed_local (q : Q) (X Y : Vertex (Sector p q) A) :
    ((embed A p q).mapFunctor X Y).IsEquivalence where
  full := ⟨fun a => ⟨a,rfl⟩⟩
  faithful := ⟨fun h => h⟩
  essSurj := ⟨fun a => ⟨⟨Subtype.ext a.eq⟩,⟨cell 1⟩⟩⟩

theorem orthogonal {q r : Q} (e : q ≠ r) (X : Vertex (Sector p q) A)
    (Y : Vertex (Sector p r) A) :
    IsEmpty ((embed A p q).obj X ⟶ (embed A p r).obj Y) := by
  refine ⟨fun f => e ?_⟩
  exact X.degree.property.symm.trans ((congrArg p f.eq).trans Y.degree.property)

/-- Closure of the actual tensor pseudofunctor under multiplication of degrees. -/
theorem degree_tensor (p : H →* Q) (X Y : Vertex H A) :
    p ((tensor H A).obj (X,Y)).degree = p X.degree * p Y.degree :=
  map_mul p _ _

include s in
theorem neutral (x : H) : p x = 1 ↔ ∃ g, i g = x := by
  change x ∈ p.ker ↔ x ∈ i.range
  rw [s.exact]

include s in
theorem trivial (g : G) : p (i g) = 1 := (s.neutral _).mpr ⟨g,rfl⟩

include s in
/-- Multiplication by an arbitrary lift of q parametrizes that whole sector.
Only the proof of surjectivity uses exactness at the middle group. -/
theorem free_transitive {q : Q} (x : Sector p q) :
    Function.Bijective (fun g : G =>
      (⟨i g * x.val,by rw [map_mul,s.trivial,x.property,one_mul]⟩ : Sector p q)) := by
  constructor
  · intro a b h
    exact s.inj (mul_right_cancel (congrArg Subtype.val h))
  · intro y
    have h : p (y.val * x.val⁻¹) = 1 := by
      rw [map_mul,map_inv,y.property,x.property,mul_inv_cancel]
    obtain ⟨g,e⟩ := (s.neutral _).mp h
    exact ⟨g,Subtype.ext (by dsimp; rw [e,inv_mul_cancel_right])⟩

/-- Each component is biequivalent to the neutral scalar bicategory, by the
pseudofunctor sending `g` to `i g * x` for the chosen lift x. -/
def component (s : Sequence i p) (A : Type*) [CommGroup A] {q : Q} (x : Sector p q) :
    TwoCategory.Biequivalence (Vertex G A) (Vertex (Sector p q) A) :=
  ⟨_,(relabel_biequivalence_iff A _).mpr (s.free_transitive x)⟩

include s in
/-- Strong grading at the level of vertices, with literal equality of the tensor. -/
theorem factor (q r : Q) (Z : Vertex H A) (e : p Z.degree = q * r) :
    ∃ X Y : Vertex H A, p X.degree = q ∧ p Y.degree = r ∧ (tensor H A).obj (X,Y) = Z := by
  obtain ⟨x,hx⟩ := s.onto q
  refine ⟨⟨x⟩,⟨x⁻¹ * Z.degree⟩,hx,?_,Vertex.ext (mul_inv_cancel_left _ _)⟩
  change p (x⁻¹ * Z.degree) = r
  rw [map_mul,map_inv,hx,e,inv_mul_cancel_left]

include s in
/-- The neutral inclusion realizes precisely all degree-one vertices, via
the underlying pseudofunctor of the canonical monoidal map. -/
theorem neutral_image (Z : Vertex H A) :
    p Z.degree = 1 ↔ ∃ Y : Vertex G A, (relabel A i).obj Y = Z := by
  rw [s.neutral]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨⟨g⟩,Vertex.ext h⟩
  · rintro ⟨Y,e⟩
    exact ⟨Y.degree,congrArg Vertex.degree e⟩

/-- A decomposition of the labels as sets. It need not respect multiplication. -/
def coordinates (s : Sequence i p) : H ≃ Q × G := by
  choose x hx using s.onto
  let e (q : Q) : G ≃ Sector p q :=
    Equiv.ofBijective _ (s.free_transitive ⟨x q,hx q⟩)
  exact (Equiv.sigmaFiberEquiv p).symm.trans
    ((Equiv.sigmaCongrRight fun q => (e q).symm).trans (Equiv.sigmaEquivProd _ _))

include s in
theorem order : Nat.card H = Nat.card Q * Nat.card G :=
  (Nat.card_congr s.coordinates).trans (Nat.card_prod _ _)

section Theorems
variable {G H Q A : Type u} [Group G] [Group H] [Group Q] [CommGroup A]
  {i : G →* H} {p : H →* Q}

/-- Exact obstruction for an extension with the given group sequence. -/
theorem graded_iff (s : Sequence i p) (M : Model G A) :
    Nonempty (Extension i M) ↔ obstruction i M = 0 :=
  extension_iff s.inj M

/-- The ranks on graded 2-vector spaces multiply by the number of sectors. -/
theorem rank (s : Sequence i p) {k : Type*} [Field k] [IsAlgClosed k]
    [Finite G] [Finite H] (M : Model G kˣ) (X : Extension i M) :
    (Presentation.mk H X.val).rank = Nat.card Q * (Presentation.mk G M).rank := by
  rw [Presentation.rank_eq,Presentation.rank_eq]
  exact s.order

end Theorems
end Sequence
end CatLib.TwoCategory.Structural.Rigidity
