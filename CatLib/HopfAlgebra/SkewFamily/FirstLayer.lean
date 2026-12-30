/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The two existence lemmas use quantum-topology cc485809, R1537.
Adapted for CatLib's Taft–Wilson theorem and Cartan data, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import CatLib.HopfAlgebra.TaftWilson
public import CatLib.HopfAlgebra.DiagonalNichols.FiniteCartan
public import CatLib.HopfAlgebra.SkewFamily.LowerBound
public import CatLib.HopfAlgebra.SkewFamily.Serre

/-! # The first coradical layer and its Cartan matrix

A maximal family supplies a basis for the entire first filtration step after
left translation by group-like elements. For groups of order prime to all
primes below eleven, the matrix of string lengths is a Cartan matrix of
finite type. Its Serre and linking relations already hold in the original
Hopf algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology.Pointed
open Coalgebra TensorProduct

variable {k H Γ ι : Type*} [Field k] [Ring H] [CommGroup Γ]

/-- A braiding over a finite group without small prime factors in its order is large. -/
theorem Datum.isLargeBraiding [Finite Γ]
    (h : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ) (D : Datum k Γ ι) :
    IsLargeBraiding D.braiding :=
  ⟨Nat.card Γ, Nat.card_pos, h, fun i j => by
    rw [Datum.braiding, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
      Units.val_one]⟩

variable {A : Type*} [Ring A] [Bialgebra k A]

namespace SkewFamily

/-- **Maximal families exist** over every group of group-like elements. -/
theorem exists_maximal_of_injective [IsAlgClosed k] [CharZero k] [Finite Γ] [FiniteDimensional k A]
    (group : Γ →* A) (hgl : ∀ a, IsGroupLikeElem k (group a)) (hinj : Function.Injective group) :
    ∃ (m : ℕ) (F : SkewFamily k A Γ (Fin m)), F.group = group ∧ F.IsMaximal := by
  let F₀ : SkewFamily k A Γ (Fin 0) :=
    { g := Fin.elim0
      χ := Fin.elim0
      group := group
      isGroupLikeElem := hgl
      x := Fin.elim0
      skew := fun i => i.elim0
      group_mul_x := fun _ i => i.elim0
      linearIndependent := by
        refine LinearIndependent.sum_type (linearIndependent_group hgl hinj)
          (linearIndependent_empty_type) ?_
        rw [Set.range_eq_empty (fun p : Γ × Fin 0 => group p.1 * p.2.elim0), Submodule.span_empty]
        exact disjoint_bot_right }
  obtain ⟨m, F, -, hF, hmax, -⟩ := F₀.exists_maximal
  exact ⟨m, F, hF, hmax⟩

variable [Bialgebra k H] {F : SkewFamily k H Γ ι}

/-- The independent family of group-likes and translates of the diagonal skew primitives. -/
def firstFamily (F : SkewFamily k H Γ ι) : Γ ⊕ Γ × ι → H :=
  Sum.elim F.group fun p => F.group p.1 * F.x p.2

/-- A translate by the inverse of the right endpoint reduces a general
skew primitive to one in a single degree of a maximal family. -/
theorem IsMaximal.mem_span (hF : F.IsMaximal) (a b : Γ) {x : H}
    (hx : IsSkewPrimitiveElem k (F.group a) (F.group b) x) :
    x ∈ Submodule.span k (Set.range F.firstFamily) := by
  let S := Submodule.span k (Set.range F.firstFamily)
  have h := hF (b⁻¹ * a) (F.group b⁻¹ * x) (by
    rw [Bialgebra.comul_mul, (F.isGroupLikeElem _).comul_eq_tmul_self,
      hx.comul_eq_tmul_add_tmul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, add_comm])
  have le : Submodule.span k (Set.range F.group) ⊔
      Submodule.span k (F.x '' {i | F.g i = b⁻¹ * a}) ≤
      S.comap (LinearMap.mulLeft k (F.group b)) := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl (b * c), map_mul F.group b c⟩
    · rintro _ ⟨i, _, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr (b,i), rfl⟩
  have h' : F.group b * (F.group b⁻¹ * x) ∈ S := le h
  rwa [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h'

/-- A maximal family gives a basis of the first coradical step. -/
theorem IsMaximal.span_firstFamily (hF : F.IsMaximal) (hp : IsPointedCoalgebra k H)
    (hG : ∀ g : GroupLike k H, g.val ∈ Set.range F.group) :
    Submodule.span k (Set.range F.firstFamily) = coalgebraCoradicalFiltration k H 1 := by
  rw [TaftWilson.coradical_one_eq_span hp, TaftWilson.firstSpan]
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨a | ⟨a,i⟩,rfl⟩
    · exact Or.inl ⟨⟨_,F.isGroupLikeElem a⟩, rfl⟩
    · refine Or.inr ⟨⟨_, F.isGroupLikeElem (a * F.g i)⟩, ⟨_, F.isGroupLikeElem a⟩, ?_⟩
      exact IsSkewPrimitiveElem.of_comul_eq_tmul_add_tmul
        (F.isGroupLikeElem _).counit_eq_one (F.isGroupLikeElem _).counit_eq_one
        ((comul_group_mul F.isGroupLikeElem (a := a) (F.comul_x i)).trans (add_comm _ _))
  · apply Submodule.span_le.mpr
    rintro _ (⟨g,rfl⟩ | ⟨g,h,hx⟩)
    · obtain ⟨a,ha⟩ := hG g
      exact Submodule.subset_span ⟨Sum.inl a, ha⟩
    · obtain ⟨a,ha⟩ := hG g
      obtain ⟨b,hb⟩ := hG h
      exact hF.mem_span a b (by rw [ha,hb]; exact hx)

end SkewFamily

/-- The first step of the coradical filtration has a diagonal basis with
finite Cartan matrix and Serre and linking relations in the ambient algebra. -/
theorem exists_cartan_firstLayer [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [CharZero k] (hp : IsPointedCoalgebra k H)
    (hc : ∀ g h : GroupLike k H, g * h = h * g)
    (horder : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card (GroupLike k H)) :
    letI : CommGroup (GroupLike k H) :=
      { (inferInstance : Group (GroupLike k H)) with mul_comm := hc }
    ∃ (m : ℕ) (F : SkewFamily k H (GroupLike k H) (Fin m)) (C : QuantumGroup.CartanDatum (Fin m)),
      F.group = GroupLike.valMonoidHom k H ∧ F.IsMaximal ∧
      Submodule.span k (Set.range F.firstFamily) = coalgebraCoradicalFiltration k H 1 ∧
      C.A = stringMatrix F.braiding ∧ C.IsFiniteType ∧
      (∀ i, 11 ≤ orderOf (F.braiding i i)) ∧
      (∀ i j, C.A i j < 0 → F.string i j (C.serreExp i j) = 0) ∧
      ∀ i j, i ≠ j → ∃ c : k, F.string i j ((-C.A i j).toNat + 1) =
        c • (1 - F.group (F.g i ^ ((-C.A i j).toNat + 1) * F.g j)) ∧
        (F.χ i ^ ((-C.A i j).toNat + 1) * F.χ j ≠ 1 →
          F.string i j ((-C.A i j).toNat + 1) = 0) := by
  let : CommGroup (GroupLike k H) :=
    { (inferInstance : Group (GroupLike k H)) with mul_comm := hc }
  let := finite_groupLike k H
  let := Fintype.ofFinite (GroupLike k H)
  obtain ⟨m,F,hF,hmax⟩ := SkewFamily.exists_maximal_of_injective (k := k)
    (GroupLike.valMonoidHom k H) (fun a => a.isGroupLikeElem_val) GroupLike.val_injective
  have hlarge := F.toDatum.isLargeBraiding horder
  let := F.moduleFinite_nullQuotient
  obtain ⟨C,hC,hfin,-⟩ := exists_cartanDatum hlarge
  have ha : IsCartanBraiding F.braiding C.A := hC.symm ▸ isCartanBraiding_stringMatrix hlarge
  have hb : ∀ i j, i ≠ j → C.A i j * C.A j i ≤ 3 := fun _ _ h => by
    rw [hC]
    exact (stringMatrix_bounds hlarge h).1
  refine ⟨m, F, C, hF, hmax, hmax.span_firstFamily hp (fun g => ⟨g, by rw [hF]; rfl⟩),
    hC, hfin, fun i => (hlarge.orderOf_diag (diag_ne_one i)).1, ?_, ?_⟩
  · exact fun _ _ h => hmax.string_eq_zero hlarge ha hb diag_ne_one h
  · exact fun _ _ h => hmax.exists_string_eq_smul hlarge ha hb diag_ne_one h

end CatLib.HopfCohomology.Pointed
