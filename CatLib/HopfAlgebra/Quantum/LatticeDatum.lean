/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:54:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootGenerators

/-! # Extending the torus of a Drinfeld–Jimbo algebra

The algebra of a Cartan datum already contains the root torus. Given an
ambient lattice, adjoin its group-like elements and identify those of the
simple roots with the existing generators. All the Serre and commutator
relations, and maps defined by them, come from the original algebra. -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι Λ : Type*} [Field k] [AddCommGroup Λ] {D : Datum k ι}

/-- A lattice containing the simple toral directions, with the integer
exponents by which its torus scales each positive root generator. -/
structure LatticeDatum (D : Datum k ι) (Λ : Type*) [AddCommGroup Λ] where
  root : ι → Λ
  pairing : ι → Λ →+ ℤ
  compatible : ∀ i j, pairing j (root i) = D.d i * D.A i j

namespace LatticeDatum
variable (L : LatticeDatum D Λ)

def includeGen (k ι Λ : Type*) [Field k] :
    FreeAlgebra k (Generator ι) →ₐ[k] FreeAlgebra k (Generator ι ⊕ Λ) :=
  FreeAlgebra.lift k (fun a => FreeAlgebra.ι k (Sum.inl a))

local notation "φ" => includeGen k ι Λ
local notation "t" => fun μ : Λ => FreeAlgebra.ι k (X := Generator ι ⊕ Λ) (Sum.inr μ)
local notation "g" => fun a : Generator ι => FreeAlgebra.ι k (X := Generator ι ⊕ Λ) (Sum.inl a)

/-- The original relations and the compatibility of the larger torus. -/
inductive Rel (L : LatticeDatum D Λ) :
    FreeAlgebra k (Generator ι ⊕ Λ) → FreeAlgebra k (Generator ι ⊕ Λ) → Prop
  | base {x y} (h : Relation D x y) : Rel L (φ x) (φ y)
  | zero : Rel L (t 0) 1
  | add (μ ν : Λ) : Rel L (t (μ + ν)) (t μ * t ν)
  | root (i) : Rel L (t (L.root i)) (g (.K i))
  | pos (μ i) : Rel L (t μ * g (.E i)) (weight D.q (L.pairing i μ) • (g (.E i) * t μ))
  | neg (μ i) : Rel L (t μ * g (.F i)) ((weight D.q (L.pairing i μ))⁻¹ • (g (.F i) * t μ))

/-- The quantum group with the extended torus. -/
abbrev AlgebraOf := RingQuot (Rel L)

local notation "π" => RingQuot.mkAlgHom k (Rel L)

/-- The canonical map from the algebra with root torus. -/
def ofRoot : U D →ₐ[k] L.AlgebraOf :=
  RingQuot.liftAlgHom k ⟨(π).comp φ, fun _ _ h => RingQuot.mkAlgHom_rel k (Rel.base (L := L) h)⟩

private theorem ofRoot_gen (a : Generator ι) : L.ofRoot (gen D a) = π (g a) := by
  rw [gen, ofRoot, RingQuot.liftAlgHom_mkAlgHom_apply, AlgHom.comp_apply, includeGen,
    FreeAlgebra.lift_ι_apply]

/-- The torus element attached to a lattice vector. -/
def toral (μ : Λ) : L.AlgebraOf := π (t μ)

@[simp] theorem toral_zero : L.toral 0 = 1 :=
  (RingQuot.mkAlgHom_rel k (Rel.zero (L := L))).trans (map_one π)

theorem toral_add (μ ν : Λ) : L.toral (μ + ν) = L.toral μ * L.toral ν :=
  (RingQuot.mkAlgHom_rel k (Rel.add (L := L) μ ν)).trans (map_mul π _ _)

theorem toral_comm (μ ν : Λ) : L.toral μ * L.toral ν = L.toral ν * L.toral μ := by
  rw [← toral_add, add_comm, toral_add]

@[simp] theorem ofRoot_K (i : ι) : L.ofRoot (K D i) = L.toral (L.root i) :=
  (L.ofRoot_gen _).trans (RingQuot.mkAlgHom_rel k (Rel.root (L := L) i)).symm

@[simp] theorem ofRoot_Kinv (i : ι) : L.ofRoot (Kinv D i) = L.toral (-L.root i) := by
  have h : L.toral (-L.root i) * L.ofRoot (K D i) = 1 := by
    rw [ofRoot_K, ← toral_add, neg_add_cancel, toral_zero]
  exact left_inv_eq_right_inv h (by rw [← map_mul, K_mul_Kinv, map_one]) |>.symm

theorem toral_mul_E (μ : Λ) (i : ι) : L.toral μ * L.ofRoot (E D i) =
    weight D.q (L.pairing i μ) • (L.ofRoot (E D i) * L.toral μ) := by
  rw [E, ofRoot_gen]
  simpa only [map_mul, map_smul, toral] using RingQuot.mkAlgHom_rel k (Rel.pos (L := L) μ i)

theorem toral_mul_F (μ : Λ) (i : ι) : L.toral μ * L.ofRoot (F D i) =
    (weight D.q (L.pairing i μ))⁻¹ • (L.ofRoot (F D i) * L.toral μ) := by
  rw [F, ofRoot_gen]
  simpa only [map_mul, map_smul, toral] using RingQuot.mkAlgHom_rel k (Rel.neg (L := L) μ i)

variable {B : Type*} [Ring B] [Algebra k B]

/-- Compatibility needed to extend a representation to the larger torus. -/
structure Compatible (f : U D →ₐ[k] B) (τ : Λ → B) : Prop where
  zero : τ 0 = 1
  add (μ ν) : τ (μ + ν) = τ μ * τ ν
  root (i) : τ (L.root i) = f (K D i)
  pos (μ i) : τ μ * f (E D i) = weight D.q (L.pairing i μ) • (f (E D i) * τ μ)
  neg (μ i) : τ μ * f (F D i) = (weight D.q (L.pairing i μ))⁻¹ • (f (F D i) * τ μ)

variable (f : U D →ₐ[k] B) (τ : Λ → B) (h : L.Compatible f τ)

omit [AddCommGroup Λ] in
private theorem restrict_lift :
    (FreeAlgebra.lift k (Sum.elim (f ∘ gen D) τ)).comp φ =
      f.comp (RingQuot.mkAlgHom k (Relation D)) := by
  apply FreeAlgebra.hom_ext
  funext a
  simp only [Function.comp_apply, AlgHom.comp_apply, includeGen, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  rfl

/-- Extend an algebra map by a compatible action of the torus. -/
def lift : L.AlgebraOf →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim (f ∘ gen D) τ), by
    intro x y r
    cases r with
    | base e =>
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply (FreeAlgebra.lift k _) φ]
      rw [restrict_lift, AlgHom.comp_apply, AlgHom.comp_apply, RingQuot.mkAlgHom_rel k e]
    | _ =>
      simp only [map_mul, map_one, map_smul, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply]
      first | exact h.zero | exact h.add _ _ | exact h.root _ | exact h.pos _ _ | exact h.neg _ _⟩

@[simp] theorem lift_toral (μ : Λ) : L.lift f τ h (L.toral μ) = τ μ := by
  rw [toral, lift, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

theorem lift_comp_ofRoot : (L.lift f τ h).comp L.ofRoot = f := by
  apply QuantumGroup.hom_ext D
  intro a
  rw [AlgHom.comp_apply, ofRoot_gen, lift, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]
  rfl

@[simp] theorem lift_ofRoot (x : U D) : L.lift f τ h (L.ofRoot x) = f x :=
  DFunLike.congr_fun (L.lift_comp_ofRoot f τ h) x

theorem hom_ext {S : Type*} [Semiring S] [Algebra k S] {a b : L.AlgebraOf →ₐ[k] S}
    (h : ∀ i, a (L.ofRoot (gen D i)) = b (L.ofRoot (gen D i)))
    (ht : ∀ μ, a (L.toral μ) = b (L.toral μ)) : a = b := by
  apply RingQuot.ringQuot_ext' k
  apply FreeAlgebra.hom_ext
  funext i
  cases i with
  | inl j => simpa only [Function.comp_apply, AlgHom.comp_apply, ofRoot_gen] using h j
  | inr μ => exact ht μ

/-- The torus and the simple positive and negative root generators
generate the full extended algebra. -/
theorem induction_on {p : L.AlgebraOf → Prop} (x : L.AlgebraOf)
    (scalar : ∀ r, p (algebraMap k _ r))
    (torus : ∀ μ, p (L.toral μ))
    (pos : ∀ i, p (L.ofRoot (E D i))) (neg : ∀ i, p (L.ofRoot (F D i)))
    (add : ∀ a b, p a → p b → p (a + b))
    (mul : ∀ a b, p a → p b → p (a * b)) : p x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel L) x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact scalar r
  | grade1 u =>
    cases u with
    | inr μ => exact torus μ
    | inl j =>
      rw [← ofRoot_gen]
      cases j with
      | E i => exact pos i
      | F i => exact neg i
      | K i => rw [ofRoot_K]; exact torus _
      | Kinv i => rw [ofRoot_Kinv]; exact torus _
  | mul _ _ h₁ h₂ => rw [map_mul]; exact mul _ _ h₁ h₂
  | add _ _ h₁ h₂ => rw [map_add]; exact add _ _ h₁ h₂

end LatticeDatum
end CatLib.QuantumGroup
