/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:01:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ValuedChains
public import CatLib.FusionCategory.Frobenius.ClosedResidue

/-! # A coefficient field in the bounded ring

A valuation ring in an algebraically closed field admits a section
of reduction fixing any subfield already inside the ring. Enlarge
the subfield maximally. It absorbs algebraic elements by integral
closedness and lifts of transcendental elements by reduction of
denominators.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ValuedDescent
open IntermediateField Polynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K L : Type*} [Field K] [Field L] (W : ValuationSubring L)

section Maximal
variable [Algebra K L]

private def inside (A : IntermediateField K L) : Prop := ∀ x ∈ A, x ∈ W

private theorem maximal_inside (h : ∀ c, algebraMap K L c ∈ W) :
    ∃ A : IntermediateField K L, Maximal (inside W) A := by
  have hb : inside W (⊥ : IntermediateField K L) := by
    intro x hx
    obtain ⟨c,rfl⟩ := mem_bot.mp hx
    exact h c
  suffices hs : ∀ c ⊆ {A : IntermediateField K L | inside W A}, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub, inside W ub ∧ ∀ z ∈ c, z ≤ ub by
    obtain ⟨A, _, ha⟩ := zorn_le_nonempty₀ _ hs _ hb
    exact ⟨A, ha⟩
  intro c hc hd y hy
  refine ⟨sSup c, ?_, fun _ hz => le_sSup hz⟩
  intro x hx
  have he : IsCompactElement (adjoin K (↑({x} : Finset L) : Set L)) := adjoin_finset_isCompactElement _
  obtain ⟨A, ha, hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp he
    c ⟨y,hy⟩ hd.directedOn (adjoin_le_iff.mpr (by simpa using hx))
  exact hc ha x (adjoin_le_iff.mp hle (Finset.mem_singleton_self x))

variable {W} {A : IntermediateField K L}

private theorem extend_inside (h : Maximal (inside (K := K) W) A) (x : L) (he : ∀ y ∈ A⟮x⟯, y ∈ W) : x ∈ A := by
  let D := A⟮x⟯.restrictScalars K
  have hd : inside W D := he
  have hle : A ≤ D := fun y hy => A⟮x⟯.algebraMap_mem (⟨y,hy⟩ : A)
  exact h.2 hd hle (show x ∈ D from mem_adjoin_simple_self A x)

private def liftField (h : inside (K := K) W A) : A →+* W :=
  A.val.toRingHom.codRestrict W.toSubring (fun x => h _ x.property)

private theorem maximal_closed [IsAlgClosed L] (h : Maximal (inside (K := K) W) A) : IsAlgClosed A := by
  let : Algebra A W := (liftField (K := K) (A := A) h.1).toAlgebra
  let : IsScalarTower A W L := IsScalarTower.of_algebraMap_eq' rfl
  apply (IsAlgClosed.algebraicClosure_eq_bot_iff A L).mp
  refine eq_bot_iff.mpr fun x hx => mem_bot.mpr ?_
  have ha := (mem_algebraicClosure_iff.mp hx).isIntegral
  refine ⟨⟨x, extend_inside h x ?_⟩, rfl⟩
  intro y hy
  let : FiniteDimensional A A⟮x⟯ := finiteDimensional_adjoin (by
    rintro _ (rfl : _ = x)
    exact ha)
  have hi : IsIntegral A y :=
    (IsIntegral.map A⟮x⟯.val (IsIntegral.of_finite A (⟨y,hy⟩ : A⟮x⟯)))
  obtain ⟨z, hz⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (hi.tower_top (A := W))
  exact hz ▸ z.property

private theorem maximal_surjective [IsAlgClosed L] (h : Maximal (inside (K := K) W) A) :
    Function.Surjective ((residue W).comp (liftField (K := K) (A := A) h.1)) := by
  let : IsAlgClosed (ResidueField W) := closed_residue W
  let : IsAlgClosed A := maximal_closed h
  let : Algebra A W := (liftField (K := K) (A := A) h.1).toAlgebra
  let : Algebra A (ResidueField W) := ((residue W).comp (liftField (K := K) (A := A) h.1)).toAlgebra
  let : IsScalarTower A W L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower A W (ResidueField W) := IsScalarTower.of_algebraMap_eq' rfl
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  by_cases hy : IsAlgebraic A (residue W x)
  · exact mem_bot.mp ((IsAlgClosed.algebraicClosure_eq_bot_iff A (ResidueField W)).mpr
      inferInstance ▸ (show residue W x ∈ algebraicClosure A (ResidueField W) from
        mem_algebraicClosure_iff.mpr hy))
  have hx : (x : L) ∈ A := by
    apply extend_inside h
    intro z hz
    obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff A _).mp hz
    by_cases hq : q = 0
    · simp [hq]
    have hq' : IsUnit (aeval x q) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      change IsScalarTower.toAlgHom A W (ResidueField W) (aeval x q) ≠ 0
      rw [← aeval_algHom_apply]
      exact fun he => hq ((transcendental_iff_injective.mp hy) (he.trans (map_zero _).symm))
    let f := IsScalarTower.toAlgHom A W L
    change aeval (f x) p / aeval (f x) q ∈ W
    rw [aeval_algHom_apply, aeval_algHom_apply, div_eq_mul_inv]
    refine W.toSubring.mul_mem (show f (aeval x p) ∈ W from (aeval x p).property) ?_
    have he : (f (↑hq'.unit⁻¹) : L) = (f (aeval x q))⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, hq'.val_inv_mul, map_one])
    rw [← he]
    exact (↑hq'.unit⁻¹ : W).property
  exact ⟨⟨x,hx⟩,rfl⟩

end Maximal

theorem coefficient_section [IsAlgClosed L] (a : K →+* W) :
    ∃ f : ResidueField W →+* W, (residue W).comp f = RingHom.id _ ∧
      ∀ x, f (residue W (a x)) = a x := by
  let : Algebra K L := (W.subtype.comp a).toAlgebra
  obtain ⟨A,h⟩ := maximal_inside (K := K) W (fun c => (a c).property)
  let b := liftField (K := K) (A := A) h.1
  let e := RingEquiv.ofBijective ((residue W).comp b) ⟨(RingHom.injective _), maximal_surjective h⟩
  refine ⟨b.comp e.symm.toRingHom, RingHom.ext (fun x => e.apply_symm_apply x), fun x => ?_⟩
  change b (e.symm (e (algebraMap K A x))) = _
  rw [e.symm_apply_apply]
  rfl

end CatLib.Frobenius.ValuedDescent
