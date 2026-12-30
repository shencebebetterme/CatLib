/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 10:59:46 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import Mathlib.RingTheory.Nullstellensatz

/-! # The affine variety of recoupling matrices

Fix the simple labels `I` and the allowed multiplicity slots `N.allows`.
Use coordinates for both `F` and its inverse `G`. Thus invertibility,
unit constraints and coherence are all polynomial equations, including
when the multiplicity spaces have dimension greater than one.

The equations have integral coefficients. Their common zeroes over
any field extension are equivalent to CatLib's recouplings. Rigidity
of the resulting monoidal category is a further condition.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7, proof
of Theorem 2.30.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules
open MvPolynomial

/-- An ambient coordinate. The first index distinguishes `F` from `G`. -/
abbrev AssociatorCoordinate (I : Type z) (M : Type) :=
  Bool × I × I × I × I × Path I M × Path I M

/-- Finite list of equation labels. The support condition removes unused
slots, so zero-dimensional channels introduce no free parameters. -/
inductive AssociatorEquation (I : Type z) (M : Type)
  | support (f : Bool) (a b c d : I) (x y : Path I M)
  | rows (a b c d : I) (x y : Path I M)
  | columns (a b c d : I) (x y : Path I M)
  | triangle (a b d : I) (i : M) (q : Path I M)
  | pentagon (a b c d e x p z t : I) (i j k l m n : M)

/-- Encode each family by an ordinary finite product of its index types. -/
instance {I : Type z} {M : Type} [Fintype I] [Fintype M] : Finite (AssociatorEquation I M) := by
  let B := I × I × I × I × Path I M × Path I M
  let T := I × I × I × M × Path I M
  let P := (I × I × I × I × I) × (I × I × I × I) × (M × M × M) × (M × M × M)
  let index : AssociatorCoordinate I M ⊕ B ⊕ B ⊕ T ⊕ P → AssociatorEquation I M
    | .inl (f,a,b,c,d,x,y) => .support f a b c d x y
    | .inr (.inl (a,b,c,d,x,y)) => .rows a b c d x y
    | .inr (.inr (.inl (a,b,c,d,x,y))) => .columns a b c d x y
    | .inr (.inr (.inr (.inl (a,b,d,i,q)))) => .triangle a b d i q
    | .inr (.inr (.inr (.inr ((a,b,c,d,e),(x,p,z,t),(i,j,k),(l,m,n))))) =>
      .pentagon a b c d e x p z t i j k l m n
  apply Finite.of_surjective index
  intro e
  cases e with
  | support f a b c d x y => exact ⟨.inl (f,a,b,c,d,x,y),rfl⟩
  | rows a b c d x y => exact ⟨.inr (.inl (a,b,c,d,x,y)),rfl⟩
  | columns a b c d x y => exact ⟨.inr (.inr (.inl (a,b,c,d,x,y))),rfl⟩
  | triangle a b d i q => exact ⟨.inr (.inr (.inr (.inl (a,b,d,i,q)))),rfl⟩
  | pentagon a b c d e x p z t i j k l m n =>
    exact ⟨.inr (.inr (.inr (.inr ((a,b,c,d,e),(x,p,z,t),(i,j,k),(l,m,n))))),rfl⟩

variable {I : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {R S : Type z} [CommRing R] [CommRing S] (N : Rules I M)

/-- The difference between the two sides of each coherence identity.
`false` is the forward matrix and `true` its inverse, stored transposed. -/
def associatorResidual (v : AssociatorCoordinate I M → R) : AssociatorEquation I M → R
  | .support f a b c d x y =>
    if N.leftValid a b c d x ∧ N.rightValid a b c d y then 0 else v (f,a,b,c,d,x,y)
  | .rows a b c d x y =>
    (∑ z, v (false,a,b,c,d,x,z) * v (true,a,b,c,d,y,z)) -
      if x = y ∧ N.leftValid a b c d x then 1 else 0
  | .columns a b c d x y =>
    (∑ z, v (true,a,b,c,d,z,x) * v (false,a,b,c,d,z,y)) -
      if x = y ∧ N.rightValid a b c d x then 1 else 0
  | .triangle a b d i q =>
    if N.allows a b d i then
      v (false,a,N.unit,b,d,(a,N.unitSlot,i),q) - if q = (b,N.unitSlot,i) then 1 else 0
    else 0
  | .pentagon a b c d e x p z t i j k l m n =>
    (∑ q : Path I M, ∑ v' : M, v (false,a,b,c,p,(x,i,j),q) *
      v (false,a,q.1,d,e,(p,q.2.2,k),(t,v',n)) *
      v (false,b,c,d,t,(q.1,q.2.1,v'),(z,l,m))) -
    ∑ g : M, v (false,x,c,d,e,(p,j,k),(z,l,g)) * v (false,a,b,z,e,(x,i,g),(t,m,n))

/-- Equations commute with every change of scalar ring `R → S`. -/
theorem map_associatorResidual (f : R →+* S) (v : AssociatorCoordinate I M → R)
    (e : AssociatorEquation I M) :
    f (N.associatorResidual v e) = N.associatorResidual (f ∘ v) e := by
  cases e <;> simp only [associatorResidual,map_sum,map_mul,map_sub,Function.comp_apply] <;>
    split_ifs <;> simp

variable (R) in
/-- The universal coherence polynomial `Pₑ` over the base ring `R`. -/
def associatorPolynomial (e : AssociatorEquation I M) : MvPolynomial (AssociatorCoordinate I M) R :=
  N.associatorResidual X e

variable (R) in
/-- The ideal cutting out the scheme of associators with fixed unitors. -/
def associatorIdeal : Ideal (MvPolynomial (AssociatorCoordinate I M) R) :=
  Ideal.span (Set.range (N.associatorPolynomial R))

/-- This ideal has an explicit finite generating family even over a
non-Noetherian coefficient ring. -/
theorem associatorIdeal_fg : (N.associatorIdeal R).FG :=
  Submodule.fg_span (Set.finite_range _)

@[simp] theorem aeval_associatorPolynomial [Algebra R S] (v : AssociatorCoordinate I M → S)
    (e : AssociatorEquation I M) :
    aeval v (N.associatorPolynomial R e) = N.associatorResidual v e := by
  have h := N.map_associatorResidual (aeval (R := R) v).toRingHom X e
  have eq : (aeval (R := R) v).toRingHom ∘ X = v := by ext; simp
  rw [eq] at h
  exact h

namespace Recoupling
variable {N}

/-- Read off both matrices as a single vector of affine coordinates. -/
def coordinates (A : N.Recoupling R) : AssociatorCoordinate I M → R
  | (false,a,b,c,d,x,y) => A.F a b c d x y
  | (true,a,b,c,d,x,y) => A.G a b c d x y

@[simp] theorem residual_coordinates (A : N.Recoupling R) (e : AssociatorEquation I M) :
    N.associatorResidual A.coordinates e = 0 := by
  cases e with
  | support f a b c d x y =>
    rw [associatorResidual]
    split
    · rfl
    · rename_i bad
      cases f
      · exact not_ne_iff.mp (fun h => bad (A.supportF a b c d x y h))
      · exact not_ne_iff.mp (fun h => bad (A.supportG a b c d x y h))
  | rows a b c d x y => exact sub_eq_zero.mpr (A.rows a b c d x y)
  | columns a b c d x y => exact sub_eq_zero.mpr (A.columns a b c d x y)
  | triangle a b d i q =>
    rw [associatorResidual]
    split
    · exact sub_eq_zero.mpr (A.triangle a b d i (by assumption) q)
    · rfl
  | pentagon a b c d e x p z t i j k l m n =>
    exact sub_eq_zero.mpr (A.pentagon a b c d e x p z t i j k l m n)

@[simp] theorem coordinates_map (A : N.Recoupling R) (f : R →+* S) :
    (A.map f).coordinates = f ∘ A.coordinates := by
  funext z
  rcases z with ⟨f,a,b,c,d,x,y⟩
  cases f <;> rfl

end Recoupling

/-- A simultaneous solution yields a recoupling, hence over a field
an actual monoidal structure on the category of graded spaces. -/
def recouplingOfSolution (v : AssociatorCoordinate I M → R)
    (h : ∀ e, N.associatorResidual v e = 0) : N.Recoupling R where
  F a b c d x y := v (false,a,b,c,d,x,y)
  G a b c d x y := v (true,a,b,c,d,x,y)
  supportF a b c d x y nz := by
    by_contra bad
    exact nz (by simpa only [associatorResidual,ite_eq_right bad] using h (.support false a b c d x y))
  supportG a b c d x y nz := by
    by_contra bad
    exact nz (by simpa only [associatorResidual,ite_eq_right bad] using h (.support true a b c d x y))
  rows a b c d x y := sub_eq_zero.mp (h (.rows a b c d x y))
  columns a b c d x y := sub_eq_zero.mp (h (.columns a b c d x y))
  triangle a b d i hi q := by
    simpa only [associatorResidual,ite_eq_left hi,sub_eq_zero] using h (.triangle a b d i q)
  pentagon a b c d e x p z t i j k l m n :=
    sub_eq_zero.mp (h (.pentagon a b c d e x p z t i j k l m n))

@[simp] theorem coordinates_recouplingOfSolution (v : AssociatorCoordinate I M → R)
    (h : ∀ e, N.associatorResidual v e = 0) :
    (N.recouplingOfSolution v h).coordinates = v := by
  funext z
  rcases z with ⟨f,a,b,c,d,x,y⟩
  cases f <;> rfl

/-- The two matrices determine a recoupling over any commutative ring. -/
theorem Recoupling.coordinates_injective {N : Rules I M} :
    Function.Injective (coordinates (N := N) (R := R)) := by
  intro A B h
  change N.recouplingOfSolution A.coordinates A.residual_coordinates =
    N.recouplingOfSolution B.coordinates B.residual_coordinates
  congr 1

variable (k K : Type z) [Field k] [Field K] [Algebra k K]

/-- The affine variety of associators, with `K`-points over the base field `k`. -/
def associatorVariety : Set (AssociatorCoordinate I M → K) :=
  zeroLocus K (N.associatorIdeal k)

theorem mem_associatorVariety (v : AssociatorCoordinate I M → K) :
    v ∈ N.associatorVariety k K ↔ ∀ e, N.associatorResidual v e = 0 := by
  rw [associatorVariety,associatorIdeal,zeroLocus_span]
  simp only [Set.mem_ofPred_eq,Set.forall_mem_range,aeval_associatorPolynomial]

/-- The `K`-points of the affine variety are precisely the recouplings
on the chosen multiplicity slots, without an extra choice of inverse. -/
def associatorVarietyEquiv : N.associatorVariety k K ≃ N.Recoupling K where
  toFun v := N.recouplingOfSolution v.val ((N.mem_associatorVariety k K _).mp v.property)
  invFun A := ⟨A.coordinates,(N.mem_associatorVariety k K _).mpr A.residual_coordinates⟩
  left_inv _ := Subtype.ext (N.coordinates_recouplingOfSolution _ _)
  right_inv _ := rfl

end CatLib.FusionMultiplicity.Rules
