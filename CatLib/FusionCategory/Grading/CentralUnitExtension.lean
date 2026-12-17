/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:49:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Center.UnitLiftTensor
public import CatLib.TensorCategory.Distinguished.RadfordPowerFinite
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Cyclic extensions detected by a central lift of the tensor unit

The half-braiding of a central lift of the tensor unit gives a tensor
automorphism of the identity. Evaluating it on the simple objects gives a
faithful grading by its scalar image. That image is a finite cyclic subgroup
of the field. This is the line-object case of the construction in EGNO 9.13.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorIdentityAut
open CategoryTheory MonoidalCategory
open scoped Classical
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)]

/-- The grading group for a tensor automorphism t is its actual scalar
image. A nonidentity automorphism gives a nontrivial group. -/
theorem exists_cyclic_grading (t : TensorIdentityAut C) (nontrivial : t ≠ 1) :
    ∃ H : Subgroup kˣ, Finite H ∧ Nontrivial H ∧ IsCyclic H ∧
      ∃ γ : FusionGrading k C H, γ.IsFaithful ∧ ∀ i, (γ.degree i : kˣ) = t.simpleScalar k i := by
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let E := characterEquiv k ss
  let χ := E t
  let U := semisimpleUniversalGrading k C
  let γ : FusionGrading k C χ.range := {
    degree := fun i => χ.rangeRestrict (U.degree i)
    mul_degree := fun i j l nonzero => by
      apply Subtype.ext
      change t.character k ss (U.degree l) = t.character k ss (U.degree i) * t.character k ss (U.degree j)
      dsimp only [U]
      rw [t.character_degree k ss l, t.character_degree k ss i, t.character_degree k ss j]
      obtain ⟨f, nz⟩ := (fusion_coeff_ne_zero_iff k i j l).mp nonzero
      exact t.simpleScalar_tensor k i j l nz }
  have surj : γ.IsFaithful := χ.rangeRestrict_surjective.comp (semisimpleUniversalGrading_faithful k ss)
  let : Finite χ.range := Finite.of_surjective γ.degree surj
  have nt : Nontrivial χ.range := by
    by_contra! singleton
    let := singleton
    apply nontrivial
    apply E.injective
    rw [map_one]
    apply MonoidHom.ext
    intro g
    have e := Subsingleton.elim (χ.rangeRestrict g) 1
    exact congrArg Subtype.val e
  let cyc : IsCyclic χ.range := isCyclic_of_injective_ringHom ((Units.coeHom k).comp χ.range.subtype)
    (Units.val_injective.comp Subtype.val_injective)
  exact ⟨χ.range, inferInstance, nt, cyc, γ, surj, fun i => t.character_degree k ss i⟩

/-- If the tensor automorphism has nontrivial prime order, the grading is
by the prescribed cyclic group of that order. This is useful when the central
lift comes from a line character of a cyclic Tannakian subcategory. -/
theorem exists_prime_grading_of_pow_eq_one (t : TensorIdentityAut C) (nt : t ≠ 1)
    {p : ℕ} (hp : p.Prime) (period : t ^ p = 1) :
    ∃ γ : FusionGrading k C (Multiplicative (ZMod p)), γ.IsFaithful := by
  obtain ⟨H, finite, nontrivial, cyclic, γ, surj, scalar⟩ := exists_cyclic_grading k t nt
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let E := characterEquiv k ss
  have pow (h : H) : h ^ p = 1 := by
    obtain ⟨i,rfl⟩ := surj h
    apply Subtype.ext
    change ((γ.degree i : kˣ) ^ p) = 1
    rw [scalar, ← t.character_degree k ss i]
    change ((E t) ((semisimpleUniversalGrading k C).degree i)) ^ p = 1
    rw [← MonoidHom.pow_apply, ← map_pow, period, map_one, MonoidHom.one_apply]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have divides : Nat.card H ∣ p := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
    exact orderOf_dvd_of_pow_eq_one (pow g)
  have card : Nat.card H = p := ((Nat.dvd_prime hp).mp divides).resolve_left
    (ne_of_gt (Finite.one_lt_card (α := H)))
  let e : H ≃* Multiplicative (ZMod p) := (card ▸ zmodCyclicMulEquiv cyclic).symm
  let δ : FusionGrading k C (Multiplicative (ZMod p)) := {
    degree := fun i => e (γ.degree i)
    mul_degree := fun i j l c => by rw [γ.mul_degree i j l c, map_mul] }
  exact ⟨δ, e.surjective.comp surj⟩

/-- A nontrivial central object which becomes the unit after forgetting
its half-braiding gives an actual faithful nontrivial cyclic grading. -/
theorem exists_cyclic_grading_of_unit_lift (Z : Center C) (forget : Z.1 ≅ 𝟙_ C)
    (nontrivial : ¬ Nonempty (Z ≅ 𝟙_ (Center C))) :
    ∃ H : Subgroup kˣ, Finite H ∧ Nontrivial H ∧ IsCyclic H ∧
      ∃ γ : FusionGrading k C H, γ.IsFaithful := by
  obtain ⟨t, ⟨e⟩⟩ := exists_centralUnit Z forget
  have nt : t ≠ 1 := by rintro rfl; exact nontrivial ⟨e ≪≫ centralUnitOneIso⟩
  obtain ⟨H, finite, size, cyc, γ, faithful, _⟩ := exists_cyclic_grading k t nt
  exact ⟨H, finite, size, cyc, γ, faithful⟩

/-- A central lift of the unit whose class has prime order gives a faithful
grading by that prime-order cyclic group. Neither a braiding nor a pivotal
structure on the original fusion category is required. -/
theorem exists_prime_grading_of_unit_lift (Z : Center C) (forget : Z.1 ≅ 𝟙_ C)
    (nontrivial : ¬ Nonempty (Z ≅ 𝟙_ (Center C))) {p : ℕ} (hp : p.Prime)
    (order : toSkeleton Z ^ p = 1) :
    ∃ γ : FusionGrading k C (Multiplicative (ZMod p)), γ.IsFaithful := by
  obtain ⟨t, ⟨e⟩⟩ := exists_centralUnit Z forget
  have nt : t ≠ 1 := by rintro rfl; exact nontrivial ⟨e ≪≫ centralUnitOneIso⟩
  apply exists_prime_grading_of_pow_eq_one k t nt hp
  apply eq_of_centralUnit_iso (k := k)
  apply (centralUnitPowIso t p).symm.trans
  apply Iso.trans _ centralUnitOneIso.symm
  apply Nonempty.some
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [toSkeleton_tensorPowerObject, ← toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩, order, Skeleton.one_eq]

end CatLib.TensorIdentityAut
