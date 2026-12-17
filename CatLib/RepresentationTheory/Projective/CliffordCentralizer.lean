/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:28:24 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.CosetGrading
public import CatLib.RepresentationTheory.Projective.CommutatorCharacter

/-! # Centralizers in projective Clifford theory

Centralizing elements have trivial scalar commutator with every element
of a perfect subgroup. In general, the same holds for the derived
group of the centralizer. Their twisted left shifts therefore preserve the
coinduction and give nonzero homogeneous self-intertwiners.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep.Clifford

open Module Subgroup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
  {N : Subgroup G} {ψ : G → G → kˣ} {ρ : N → End k M}
  (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))

include hc in
/-- The regular projective action, on coordinates in the field universe,
allows the commutator calculation for an arbitrary normalized cocycle. -/
theorem exists_regular [Finite G] : ∃ X : ProjectiveRep ψ, Nontrivial X.V := by
  let := Fintype.ofFinite G
  let A := TwistedActionAlgebra.algebra _ _ hc
  let b := TwistedActionAlgebra.basis _ _ hc
  let : FiniteDimensional k A := Module.Finite.of_basis b
  let : Nontrivial A := ⟨0, b ((),1), (b.ne_zero _).symm⟩
  let : Module.Free k A := Module.Free.of_basis b
  let e := (finBasis k A).equivFun
  let V := Fin (finrank k A) → k
  let α : A →ₐ[k] End k V := (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k A)
  let X : ProjectiveRep ψ :=
    { V := ModuleCat.of k V
      ρ := fun g => α (b ((),g))
      ρ_one := by
        have eq : b ((),1) = 1 := by simpa using TwistedActionAlgebra.sum_basis_one _ _ hc
        rw [eq, map_one]
      ρ_mul := by
        intro i j
        have eq : b ((),i) * b ((),j) = (ψ i j : k) • b ((),i*j) := by
          simpa using TwistedActionAlgebra.basis_mul _ _ hc ((),i) ((),j)
        rw [← map_mul, eq, map_smul] }
  let : Nontrivial X.V := e.injective.nontrivial
  exact ⟨X, inferInstance⟩

include hc in
/-- Perfect normal subgroups have no nontrivial scalar characters. -/
theorem commutes_perfect [Finite G] [Group.IsPerfect N] {z : G}
    (hz : z ∈ centralizer (N : Set G)) (a : N) : ψ z a = ψ a z := by
  obtain ⟨X, _⟩ := exists_regular hc
  exact div_eq_one.mp (X.commutatorScalar_perfect N
    (fun t => mem_centralizer_iff.mp hz _ t.property) a)

include hc in
/-- Even for a nonperfect subgroup, the derived group of its centralizer
lifts to operators commuting with the entire subgroup. -/
theorem commutes_derived [Finite G] {z : centralizer (N : Set G)}
    (hz : z ∈ commutator (centralizer (N : Set G))) (a : N) :
    ψ z a = ψ a z := by
  obtain ⟨X, _⟩ := exists_regular hc
  let χ := X.commutatorCharacter (centralizer (N : Set G)) a
    (fun y => (mem_centralizer_iff.mp y.property _ a.property).symm)
  exact div_eq_one.mp (Abelianization.commutator_subset_ker χ hz)

local notation "W" => coinduced ψ ρ
local notation "R" => coinducedShift ρ hc
local notation "B" => commutant (R)

/-- Twisted left translation by a centralizing element commutes with the
twisted right translations defining the ambient group action. -/
def centralShift {z : G} (hz : z ∈ centralizer (N : Set G))
    (symm : ∀ a : N, ψ z a = ψ a z) : B := by
  refine ⟨{
    toFun := fun f => ⟨fun x => (ψ z x : k) • f.val (z*x), by
      intro a x
      have az : (a : G) * z = z * a := mem_centralizer_iff.mp hz _ a.property
      dsimp only
      rw [map_smul, f.property, smul_smul, smul_smul, ← cocycle_scalar hc,
        ← cocycle_scalar hc, symm a, ← mul_assoc, ← mul_assoc, az]⟩
    map_add' := by intro f g; ext x; simp [smul_add]
    map_smul' := by intro c f; ext x; simp [smul_comm c] }, ?_⟩
  · apply mem_commutant.mpr
    intro y f
    ext x
    change (ψ x y : k) • (ψ z (x*y) : k) • f.val (z*(x*y)) =
      (ψ z x : k) • (ψ (z*x) y : k) • f.val (z*x*y)
    rw [smul_smul, smul_smul, cocycle_scalar hc, mul_assoc]

theorem centralShift_ne_zero [Nontrivial (W)] {z : G} (hz : z ∈ centralizer (N : Set G))
    (symm : ∀ a : N, ψ z a = ψ a z) :
    centralShift (ρ := ρ) hc hz symm ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_ne (0 : W)
  intro eq
  apply hf
  ext x
  have h := congrArg (fun A : B => (A.val f).val (z⁻¹*x)) eq
  change (ψ z (z⁻¹*x) : k) • f.val (z*(z⁻¹*x)) = 0 at h
  rw [mul_inv_cancel_left] at h
  exact (smul_eq_zero.mp h).resolve_left (ψ _ _).ne_zero

/-- Using the inverse centralizing element puts the desired coset in the support. -/
theorem centralShift_grade [N.Normal] {z : G} (hz : z ∈ centralizer (N : Set G))
    (symm : ∀ a : N, ψ z a = ψ a z) :
    grade ((QuotientGroup.mk' N z)⁻¹) (centralShift (ρ := ρ) hc hz symm) := by
  intro s f
  ext x
  simp [cut_apply, centralShift, map_mul]
  split_ifs with a b b
  · rfl
  · exact (b (by rw [a])).elim
  · exact (a (mul_left_cancel b)).elim
  · rfl

end CatLib.ProjectiveRep.Clifford
