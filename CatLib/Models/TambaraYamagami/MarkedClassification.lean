/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:41 +08:00
-/
module
/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The sign parametrization follows quantum-topology 4934c65,
Lemmas/TambaraYamagami/Bicharacter.lean.
-/

public import CatLib.Models.TambaraYamagami.ClassificationTheorem
public import CatLib.Algebra.Bicharacter.Duality
public import CatLib.FusionCategory.Deformation.AssociatorFiniteness

/-!
# Tambara–Yamagami categorifications with the basis fixed

A marked equivalence between two standard models acts identically on
the labels. The vertex gauge therefore fixes the bicharacter and scalar
separately. Conversely the inverse of the graded presentation in the
reconstruction respects every label. This proves the fixed-basis version of
the Tambara–Yamagami classification, quantum-topology R132.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory FusionMultiplicity.Rules.Recoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {A : Type z} [AddGroup A] [Fintype A] [DecidableEq A] {n : ℕ} (e : Fin n ≃ Label A)
    {k : Type z} [Field k] [IsAlgClosed k]

/-- Read off the prescribed table with the numbering undone. -/
theorem fusion_of_marking {C : Type*} [CategoryTheory.Category C] [FusionCategory k C]
    (Q : Categorification (table_laws e).basedRingData k C) (a b c : Label A) :
    let f := e.symm.trans Q.indices
    fusionMultiplicity k (f a).rep (f b).rep (f c).rep = fusion a b c := by
  let R : FusionTable.Realization k (table_laws e) := ⟨C,Q⟩
  let := SimpleClass.fintype k C
  have h := congrFun (congrFun (congrFun R.categoryTable_indices (e.symm a))
    (e.symm b)) (e.symm c)
  simpa only [table, Equiv.apply_symm_apply] using! h

end

variable {A : Type z} [AddCommGroup A] [DecidableEq A] [Fintype A]
    {n : ℕ} (e : Fin n ≃ Label A)
    {k : Type z} [Field k] [IsAlgClosed k]

/-- The marked class associated to a parameter pair. -/
def markedClass (p : {p : (A → A → kˣ) × k // IsParameterPair p.1 p.2}) :
    Quotient (Categorification.modelSetoid.{z + 1,z} (table_laws e).basedRingData k) := by
  let := p.property
  exact Quotient.mk _ ⟨⟨Category p.val.1 p.val.2⟩, (realization p.val.1 p.val.2 e).identification⟩

/-- Preserving all basis labels makes the induced permutation trivial.
The remaining vertex gauge does not change either parameter. -/
theorem markedClass_injective : Function.Injective (markedClass (k := k) e) := by
  rintro ⟨⟨χ,τ⟩,p⟩ ⟨⟨ψ,σ⟩,q⟩ eq
  change IsParameterPair χ τ at p
  change IsParameterPair ψ σ at q
  have rel : (realization χ τ e).identification.BasedEquivalent
      (realization ψ σ e).identification := Quotient.exact eq
  obtain ⟨E,lin,⟨mon⟩,h⟩ := rel
  have fixed (x : Label A) : labelMap E x = x := by
    obtain ⟨i,rfl⟩ := e.surjective x
    apply (simpleEquiv ψ σ).injective
    apply (SimpleClass.of_eq_iff).mpr
    exact ⟨(labelMapIso E (e i)).symm ≪≫
      (E.functor.mapIso (SimpleClass.repOfIso (line χ τ (e i)))).symm ≪≫
      (h i).some ≪≫ SimpleClass.repOfIso (line ψ σ (e i))⟩
  obtain ⟨u,hu⟩ := exists_gauge E
  have g : Recoupling.gaugeTransform u (fSymbol χ τ) = fSymbol ψ σ := by
    funext a b c d x y
    simpa only [fixed] using! (hu a b c d x y).symm
  exact Subtype.ext (Prod.ext (parameters_eq_of_gauge g).1 (parameters_eq_of_gauge g).2)

/-- The inverse of the graded presentation respects the original labels,
so every marked class is obtained from a standard pair. -/
theorem markedClass_surjective : Function.Surjective (markedClass (k := k) e) := by
  intro z
  obtain ⟨⟨X,Q⟩,rfl⟩ := Quotient.exists_rep z
  let f := e.symm.trans Q.indices
  let s := split_of_isAlgClosed X.carrier k
  let h := fusion_of_marking e Q
  let P := presentationOfFusion k f s h
  obtain ⟨χ,τ,p,E,mono,lin,objects⟩ := reconstructWithObjects P
  refine ⟨⟨(χ,τ),p⟩, Eq.symm (Quotient.sound ?_)⟩
  change Q.BasedEquivalent (realization χ τ e).identification
  refine ⟨E,lin,mono,fun i => ?_⟩
  have ei : f (e i) = Q.indices i := by simp [f]
  exact ⟨E.functor.mapIso ((eqToIso (congrArg SimpleClass.rep ei)).symm ≪≫
      (presentationOfFusionLineIso k f s h (e i)).symm) ≪≫
    (objects (line χ τ (e i))).some ≪≫ (SimpleClass.repOfIso (line χ τ (e i))).symm⟩

/-- With labels fixed, the full pair classifies the marked categorification.
No quotient by automorphisms of the group is taken. -/
def markedEquiv :
    Quotient (Categorification.modelSetoid.{z + 1,z} (table_laws e).basedRingData k) ≃
      {p : (A → A → kˣ) × k // IsParameterPair p.1 p.2} :=
  (Equiv.ofBijective (markedClass e) ⟨markedClass_injective e, markedClass_surjective e⟩).symm

variable [CharZero k]

/-- Choosing a square root of the inverse order identifies the two
possible normalizations with the two signs. -/
theorem nonempty_scalarEquiv {c : k} (hc : c ≠ 0) :
    Nonempty ({τ : k // c * τ ^ 2 = 1} ≃ ℤˣ) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by decide)
  have hn : r ≠ 0 := by
    intro h
    exact (inv_ne_zero hc) (hr.symm.trans (by rw [h, zero_pow (by decide : 2 ≠ 0)]))
  have roots (τ : k) : c * τ ^ 2 = 1 ↔ τ = r ∨ τ = -r := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, hr, mul_comm, mul_eq_one_iff_eq_inv₀ hc]
  let f : ℤˣ → {τ : k // c * τ ^ 2 = 1} := fun ε =>
    ⟨(ε.val : k) * r, (roots _).mpr (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp)⟩
  refine ⟨(Equiv.ofBijective f ⟨?_,?_⟩).symm⟩
  · intro ε δ h
    exact Units.ext (Int.cast_injective (α := k)
      (mul_right_cancel₀ hn (congrArg Subtype.val h)))
  · rintro ⟨τ,h⟩
    rcases (roots τ).mp h with rfl | rfl
    · exact ⟨1,Subtype.ext (by simp [f])⟩
    · exact ⟨-1,Subtype.ext (by simp [f])⟩

omit [DecidableEq A] in
/-- Over an algebraically closed field of characteristic zero, the parameters
are symmetric character-group isomorphisms and a sign. -/
theorem nonempty_parameterEquiv :
    Nonempty ({p : (A → A → kˣ) × k // IsParameterPair p.1 p.2} ≃
      {φ : Multiplicative A ≃* (Multiplicative A →* kˣ) // ∀ a b, φ a b = φ b a} × ℤˣ) := by
  let d := IsNondegenerateBicharacter.dualityEquiv (A := A) (k := k)
  obtain ⟨s⟩ := nonempty_scalarEquiv (show (Fintype.card A : k) ≠ 0 from
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨{
    toFun := fun p => (d ⟨p.val.1, p.property.toIsNondegenerateBicharacter⟩,
      s ⟨p.val.2, p.property.card_mul_sq⟩)
    invFun := fun q => ⟨((d.symm q.1).val, (s.symm q.2).val),
      isParameterPair_iff.mpr ⟨(d.symm q.1).property,(s.symm q.2).property⟩⟩
    left_inv := fun p => Subtype.ext (Prod.ext (by simp) (by simp))
    right_inv := fun q => Prod.ext (by simp) (by simp) }⟩

/-- The quotient by label-preserving linear tensor equivalence is
parametrized by symmetric self-dualities and a sign. -/
theorem categorification_classification :
    Nonempty (Quotient (Categorification.modelSetoid.{z + 1,z} (table_laws e).basedRingData k) ≃
      {φ : Multiplicative A ≃* (Multiplicative A →* kˣ) // ∀ a b, φ a b = φ b a} × ℤˣ) :=
  nonempty_parameterEquiv.map (markedEquiv e |>.trans)

/-- The Tambara–Yamagami ring is categorifiable if and only if its group
is abelian. This includes groups of order one and two. -/
theorem nonempty_categorification_iff {B : Type z} [AddGroup B] [Fintype B] [DecidableEq B]
    (k : Type z) [Field k] [IsAlgClosed k] [CharZero k] (b : Fin n ≃ Label B) :
    Nonempty (Categorification.Model.{z + 1,z} (table_laws b).basedRingData k) ↔
      ∀ x y : B, x + y = y + x := by
  constructor
  · rintro ⟨⟨X,Q⟩⟩
    exact add_comm_of_fusion k (b.symm.trans Q.indices) (split_of_isAlgClosed X.carrier k)
      (fusion_of_marking b Q)
  · intro comm
    let : AddCommGroup B := { ‹AddGroup B› with add_comm := comm }
    obtain ⟨χ,hχ⟩ := IsNondegenerateBicharacter.exists_pairing B k
    obtain ⟨s⟩ := nonempty_scalarEquiv (show (Fintype.card B : k) ≠ 0 from
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    let τ := s.symm 1
    let : IsParameterPair χ τ.val := isParameterPair_iff.mpr ⟨hχ,τ.property⟩
    exact ⟨⟨Category χ τ.val⟩,(realization χ τ.val b).identification⟩

end CatLib.TambaraYamagami
