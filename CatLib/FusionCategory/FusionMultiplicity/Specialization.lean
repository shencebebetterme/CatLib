/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:33:55 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.LineDuality
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import Mathlib.RingTheory.FiniteType

/-! # Base change of rigid fusion rules and associators

Both the associator and its inverse are part of the presentation. All
coherence equations are polynomial. Duality requires a unit in each
vacuum channel of `F(a,a*,a;a)`, so it persists in every field fiber.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory
variable {I : Type z} {M : Type} {R S : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [CommRing R] [CommRing S] {N : Rules I M}

namespace Recoupling

/-- Entrywise specialization respects triangle, pentagon and the two
inverse equations. No injectivity is required. -/
def map (D : N.Recoupling R) (f : R →+* S) : N.Recoupling S where
  F a b c d x y := f (D.F a b c d x y)
  G a b c d x y := f (D.G a b c d x y)
  supportF a b c d x y h := D.supportF a b c d x y (fun e => h (by rw [e,map_zero]))
  supportG a b c d x y h := D.supportG a b c d x y (fun e => h (by rw [e,map_zero]))
  rows a b c d x y := by simpa using congrArg f (D.rows a b c d x y)
  columns a b c d x y := by simpa using congrArg f (D.columns a b c d x y)
  triangle a b d i h q := by simpa using congrArg f (D.triangle a b d i h q)
  pentagon a b c d e x p z t i j k l m n := by
    simpa only [map_sum,map_mul] using congrArg f (D.pentagon a b c d e x p z t i j k l m n)

/-- Restrict the coefficient ring whenever it contains every matrix entry. -/
def restrict (D : N.Recoupling R) (T : Subalgebra ℤ R)
    (hF : ∀ a b c d x y, D.F a b c d x y ∈ T) (hG : ∀ a b c d x y, D.G a b c d x y ∈ T) :
    N.Recoupling T where
  F a b c d x y := ⟨_, hF a b c d x y⟩
  G a b c d x y := ⟨_, hG a b c d x y⟩
  supportF a b c d x y h := D.supportF a b c d x y (fun e => h (Subtype.ext e))
  supportG a b c d x y h := D.supportG a b c d x y (fun e => h (Subtype.ext e))
  rows a b c d x y := by apply Subtype.ext; simpa [apply_ite] using D.rows a b c d x y
  columns a b c d x y := by apply Subtype.ext; simpa [apply_ite] using D.columns a b c d x y
  triangle a b d i h q := by apply Subtype.ext; simpa [apply_ite] using D.triangle a b d i h q
  pentagon a b c d e x p z t i j k l m n := by
    apply Subtype.ext
    simpa using D.pentagon a b c d e x p z t i j k l m n

end Recoupling

/-- A rigid form over a commutative ring. The two snake contractions
are equal units. This definition uses no categorical structure on the fibers. -/
structure RigidForm (N : Rules I M) (R : Type z) [CommRing R] where
  data : N.Recoupling R
  dual : I → I
  invol : Function.Involutive dual
  uniqueVac : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot)
  invertible : ∀ a, IsUnit (data.F a (dual a) a a N.vacuum N.vacuum)
  snake : ∀ a, data.G (dual a) a (dual a) (dual a) N.vacuum N.vacuum =
    data.F a (dual a) a a N.vacuum N.vacuum

namespace RigidForm
variable (D : N.RigidForm R)

/-- Base change of a rigid form along `R → S`. -/
def map (f : R →+* S) : N.RigidForm S where
  data := D.data.map f
  dual := D.dual
  invol := D.invol
  uniqueVac := D.uniqueVac
  invertible a := (D.invertible a).map f
  snake a := congrArg f (D.snake a)

@[simp] theorem map_id : D.map (RingHom.id R) = D := rfl

theorem map_comp {T : Type z} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (D.map f).map g = D.map (g.comp f) := rfl

variable {k L : Type z} [Field k] [Field L]

/-- The tensor category of a field-valued form. -/
abbrev Space (P : N.RigidForm k) := P.data.Space

/-- The vacuum coefficients give duals for all homogeneous lines and
hence for arbitrary finite direct sums. -/
@[instance_reducible] def rigid (P : N.RigidForm k) : RigidCategory P.Space :=
  P.data.rigidOfDualLabels P.dual P.invol fun a =>
    P.data.exactPairingOfVacuum a (P.dual a) (P.uniqueVac a) (P.invertible a).ne_zero (P.snake a)

/-- Fusion structure in any field fiber, using the original associator
and the chosen duality on simple labels. -/
@[instance_reducible] def fusion (P : N.RigidForm k) : FusionCategory k P.Space := by
  let := P.rigid
  exact FusionCategory.ofExisting k P.Space

/-- The two actual tensor categories have identical Grothendieck tables
under the labelings by their homogeneous lines. -/
theorem fiber_table (f : R →+* k) (g : R →+* L) {n : ℕ} (e : Fin n ≃ I) :
    categoryTable k ((D.map f).data.numbering e) = categoryTable L ((D.map g).data.numbering e) := by
  funext a b c
  rw [Recoupling.categoryTable_numbering,Recoupling.categoryTable_numbering]

/-- Every form over a field descends to a finitely generated coefficient
ring. Include the inverses of the vacuum entries among the generators. -/
theorem exists_finiteType_model_in (P : N.RigidForm k) (U : Subalgebra ℤ k)
    (hf : ∀ a b c d x y, P.data.F a b c d x y ∈ U)
    (hg : ∀ a b c d x y, P.data.G a b c d x y ∈ U)
    (hi : ∀ a, (P.data.F a (P.dual a) a a N.vacuum N.vacuum)⁻¹ ∈ U) :
    ∃ (T : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ T) (Q : N.RigidForm T),
      Q.map T.val.toRingHom = P ∧ T ≤ U := by
  classical
  let X := I × I × I × I × Path I M × Path I M
  let entry (F : I → I → I → I → Path I M → Path I M → k) (x : X) :=
    F x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  let v (a : I) := P.data.F a (P.dual a) a a N.vacuum N.vacuum
  let s := (Set.range (entry P.data.F) ∪ Set.range (entry P.data.G)) ∪ Set.range (fun a => (v a)⁻¹)
  have hs : s.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let T := Algebra.adjoin ℤ s
  have hF (a b c e : I) (x y : Path I M) : P.data.F a b c e x y ∈ T :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨(a,b,c,e,x,y),rfl⟩))
  have hG (a b c e : I) (x y : Path I M) : P.data.G a b c e x y ∈ T :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(a,b,c,e,x,y),rfl⟩))
  let Q := P.data.restrict T hF hG
  have unit (a : I) : IsUnit (Q.F a (P.dual a) a a N.vacuum N.vacuum) := by
    apply IsUnit.of_mul_eq_one (⟨(v a)⁻¹,Algebra.subset_adjoin (Or.inr ⟨a,rfl⟩)⟩ : T)
    exact Subtype.ext (mul_inv_cancel₀ (P.invertible a).ne_zero)
  refine ⟨T,Algebra.FiniteType.adjoin_of_finite hs,
    ⟨Q,P.dual,P.invol,P.uniqueVac,unit,fun a => Subtype.ext (P.snake a)⟩,rfl,Algebra.adjoin_le ?_⟩
  rintro _ ((⟨x,rfl⟩ | ⟨x,rfl⟩) | ⟨a,rfl⟩)
  · exact hf ..
  · exact hg ..
  · exact hi a

/-- The finitely many coefficients and vacuum inverses generate a common model. -/
theorem exists_finiteType_model (P : N.RigidForm k) :
    ∃ (T : Subalgebra ℤ k) (_ : Algebra.FiniteType ℤ T) (Q : N.RigidForm T),
      Q.map T.val.toRingHom = P := by
  obtain ⟨T,fg,Q,e,_⟩ := P.exists_finiteType_model_in ⊤
    (by simp) (by simp) (by simp)
  exact ⟨T,fg,Q,e⟩

end RigidForm
end CatLib.FusionMultiplicity.Rules
