/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:49:14 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Restriction
public import CatLib.Classification.RankFour.AdjointE8.Centrality
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.FusionCategory.Center.RestrictionGram
public import CatLib.Modular.GaloisPermutation
public import CatLib.Modular.RibbonDivisibility
public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure

/-! # The central Fibonacci simple of any adjoint E₈ realization

Apply the signed Galois permutation to the actual Drinfeld center and the
first twist identity to the induction of the Fibonacci simple. Together
with the fusion table they force an irreducible lift, without assuming
that the given category was obtained by condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 4 ≃ SimpleClass C} (h : categoryTable ℂ e = Model.adjointE8.table)

def centerRow (e : Fin 4 ≃ SimpleClass C) (b : SimpleClass (Center C)) : Row :=
  fun i => restrictionCoeff ℂ (Center.forget C) (e i) b

section
variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)

omit [Fintype (SimpleClass (Center C))] in
theorem centerRow_value (b : SimpleClass (Center C)) :
    (Character.ofTable h p).value (centerRow e b) = pivotalDimension ℂ p b.rep.1 := by
  have hu := (Model.adjointE8.table_laws.simple_labels ℂ e h).1
  rw [pivotalDimension_sum_simples ℂ p b.rep.1,← e.sum_comp,Fin.sum_univ_four,hu,
    pivotalDimension_unit_class,mul_one]
  simp only [Character.value,centerRow,Int.cast_natCast,hu]
  rfl

omit [Fintype (SimpleClass (Center C))] in
theorem character_dimension : (Character.ofTable h p).D =
    ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  have hu := (Model.adjointE8.table_laws.simple_labels ℂ e h).1
  rw [Character.dimension,← e.sum_comp,Fin.sum_univ_four,hu,
    pivotalDimension_unit_class,one_pow]
  rfl

include h hs in
theorem centerRow_permutation :
    ∀ b, ∃ d, shift (centerRow e b) = centerRow e d ∨
      shift (centerRow e b) = -centerRow e d := by
  let := FusionCategory.center ℂ C
  let r := ribbonCenterOfSpherical ℂ p hs
  let q := Character.ofTable h p
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have sq : q.D ^ 2 = ∑ b, ribbonSimpleDimensionOver ℂ r b ^ 2 := by
    simp_rw [← ribbonTrace_id_eq_ribbonSimpleDimensionOver]
    rw [character_dimension h p]
    exact (sphericalCenter_dimension_square ℂ p hs).symm
  have vac (b : SimpleClass (Center C)) :
      r.sMatrix ℂ (fusionUnitClass ℂ) b = q.value (centerRow e b) := by
    rw [sMatrix_vacuum_over,← ribbonTrace_id_eq_ribbonSimpleDimensionOver,
      centerDimension_eq_pivotalDimension p r ht]
    exact (centerRow_value h p b).symm
  obtain ⟨σ,act⟩ := q.normalized
  obtain ⟨π,ε,sgn,m⟩ :=
    ribbon_galois_signed_permutation ℂ r (centerRibbon_isModular_over ℂ p hs) sq σ
  intro b
  have eq := m b (fusionUnitClass ℂ)
  rw [vac,vac,act] at eq
  refine ⟨π b,?_⟩
  rcases sgn b with t|t
  · rw [t,one_mul] at eq
    exact .inl (q.injective ((div_left_inj' q.nonzero).mp eq))
  · rw [t,neg_one_mul,← neg_div,← q.value_neg] at eq
    exact .inr (q.injective ((div_left_inj' q.nonzero).mp eq))

/-- The normalized restriction matrix satisfies the orbit and moment
constraints used in the extraction of the Fibonacci row. -/
def centerRestriction (h : categoryTable ℂ e = Model.adjointE8.table)
    (p : PivotalStructure C) (hs : p.IsSpherical) : Restriction (SimpleClass (Center C)) := by
  let := FusionCategory.center ℂ C
  let r := ribbonCenterOfSpherical ℂ p hs
  let q := Character.ofTable h p
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have hu := (Model.adjointE8.table_laws.simple_labels ℂ e h).1
  refine ⟨q,centerRow e,fun _ _ => Int.natCast_nonneg _,?_,centerRow_permutation h p hs,?_,
    twistScalar ℂ r,ribbonTwist_norm_one r,?_,?_⟩
  · intro j
    have g := induction_gram_numbered e 1 j
    rw [h] at g
    have w : (∑ l, ∑ k, Model.adjointE8.table 1 l k * Model.adjointE8.table l j k : ℕ) =
        (fibGram j).toNat :=
      (show ∀ j, (∑ l, ∑ k, Model.adjointE8.table 1 l k *
        Model.adjointE8.table l j k : ℕ) = (fibGram j).toNat by decide +kernel) j
    have nn : 0 ≤ fibGram j := (by decide : ∀ i, 0 ≤ fibGram i) j
    rw [← Int.toNat_of_nonneg nn,← w,← g]
    simp [centerRow]
  · intro v
    change conj ((v 0 : ℂ) + v 1 * pivotalDimension ℂ p (e 1).rep +
      v 2 * pivotalDimension ℂ p (e 2).rep + v 3 * pivotalDimension ℂ p (e 3).rep) = _
    simp only [map_add,map_mul,map_intCast,sphericalDimension_real p hs]
    rfl
  · intro b ne
    apply inducedUnitSupport_twist p r ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have adj := adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2 (e 0) b
    change _ = restrictionCoeff ℂ (Center.forget C) (e 0) b at adj
    have z : Module.finrank ℂ (b.rep ⟶ (inductionAdjunction (C := C) ℂ).1.obj (e 0).rep) ≠ 0 :=
      fun a => ne (by simp [centerRow,← adj,a])
    rw [hu] at z
    let iso := (inductionAdjunction (C := C) ℂ).1.mapIso (fusionUnitClassRepIso (C := C) ℂ)
    exact ((Linear.homCongr ℂ (Iso.refl b.rep) iso).finrank_eq.symm.trans_ne z)
  · have t := induction_twistTrace_zero_of_hom_zero p hs r ht (e 1).rep (by
      intro f
      by_contra hf
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      have : IsIso f := (isIso_iff_nonzero f).mpr hf
      have eq := (SimpleClass.eq_fusionUnitClass_iff ℂ).mpr ⟨(asIso f).symm⟩
      exact (by decide : (1 : Fin 4) ≠ 0) (e.injective (eq.trans hu.symm)))
    let I := (inductionAdjunction (C := C) ℂ).1
    have z : ribbonTrace ℂ r (I.obj (e 1).rep) (r.θ.hom.app _) = 0 :=
      (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm t).trans (map_zero _)
    have u := ribbonTrace_twist_pow ℂ r (I.obj (e 1).rep) 1
    simp only [pow_one] at u
    refine Eq.trans ?_ (u.symm.trans z)
    apply Finset.sum_congr rfl
    intro b _
    have m : Module.finrank ℂ (b.rep ⟶ I.obj (e 1).rep) =
        restrictionCoeff ℂ (Center.forget C) (e 1) b :=
      adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2 (e 1) b
    rw [m,centerDimension_eq_pivotalDimension p r ht,← centerRow_value h p]
    simp only [q,centerRow,Int.cast_natCast]
    ring

end

include h

/-- A central simple restricting to the nontrivial Fibonacci label exists
in every categorification of the ring. -/
theorem central_simple :
    ∃ b : SimpleClass (Center C), Nonempty (b.rep.1 ≅ (e 1).rep) := by
  let := Fintype.ofEquiv _ e
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := spherical_of_rank_four ((Nat.card_congr e.symm).trans (Nat.card_fin 4))
  obtain ⟨b,hb⟩ := (centerRestriction h p hs).fibonacci
  change centerRow e b = ![0,1,0,0] at hb
  refine ⟨b,iso_of_simple_multiplicities ℂ b.rep.1 (e 1) ?_⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  have a : (Module.finrank ℂ ((e j).rep ⟶ b.rep.1) : ℤ) =
      (![0,1,0,0] : Row) j := congrFun hb j
  rw [e.injective.eq_iff]
  exact Int.ofNat_injective (a.trans (by fin_cases j <;> simp))

/-- Existence and uniqueness of the lift are intrinsic; no choice of
equivalence to the concrete algebra model is needed. -/
@[instance_reducible] def uniqueCentralLift : Unique (HalfBraiding (e 1).rep) where
  default := TensorIdentityAut.transportHalfBraiding (central_simple h).choose.rep.2
    (central_simple h).choose_spec.some
  uniq _ := (unique_halfBraiding h).elim _ _

end CatLib.RankFour.AdjointE8
