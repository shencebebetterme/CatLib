/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:42:44 +08:00
-/
module

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Solvable extensions and nilpotence under scalar extension -/

@[expose] public section

namespace CatLib.LieTheory
open LieAlgebra
/-- If the kernel and target of `f : L →ₗ⁅R⁆ Q` are solvable, then `L` is solvable.
If their derived series end in degrees `a` and `b`, degree `a + b` suffices for `L`. -/
theorem isSolvable_of_ker (R : Type*) {L Q : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [LieRing Q] [LieAlgebra R Q] (f : L →ₗ⁅R⁆ Q)
    [IsSolvable f.ker] [IsSolvable Q] : IsSolvable L := by
  obtain ⟨a, ha⟩ := IsSolvable.solvable R f.ker
  obtain ⟨b, hb⟩ := IsSolvable.solvable R Q
  have hle : derivedSeries R L b ≤ f.ker := LieIdeal.map_eq_bot_iff.mp
    (eq_bot_iff.mpr ((LieIdeal.derivedSeries_map_le (f := f) b).trans hb.le))
  apply (isSolvable_iff R L).mpr
  refine ⟨a + b, eq_bot_iff.mpr ?_⟩
  rw [derivedSeries_def, derivedSeriesOfIdeal_add]
  exact (derivedSeriesOfIdeal_mono hle a).trans ((LieIdeal.derivedSeries_eq_bot_iff _ _).mp ha).le

open TensorProduct in
/-- A faithfully flat scalar extension preserves and reflects nilpotence of a Lie
module. Its lower central series is the base change of the original series (Kirillov 5.29). -/
theorem isNilpotent_tensorProduct_iff (R A L M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Module.FaithfullyFlat R A] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] :
    LieModule.IsNilpotent (A ⊗[R] L) (A ⊗[R] M) ↔ LieModule.IsNilpotent L M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  rw [LieModule.isNilpotent_iff A] at h
  obtain ⟨k,hk⟩ := h
  rw [LieModule.isNilpotent_iff R]
  refine ⟨k,eq_bot_iff.mpr ?_⟩
  intro m hm
  rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange] at hk
  have hz := hk.le (LieSubmodule.tmul_mem_baseChange_of_mem (1 : A) hm)
  rw [LieSubmodule.mem_bot] at hz ⊢
  rwa [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at hz
variable {R L Q : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing Q] [LieAlgebra R Q]
private def preimageLieHom (f : L →ₗ⁅R⁆ Q) (J : LieIdeal R Q) : J.comap f →ₗ⁅R⁆ J where
  toLinearMap := (f.toLinearMap.comp (J.comap f).incl.toLinearMap).codRestrict J.toSubmodule
    (fun x ↦ x.property)
  map_lie' := fun {x y} ↦ Subtype.ext (f.map_lie (x : L) (y : L))

/-- When `ker f` is solvable, the inverse image of a solvable ideal `J` is solvable. -/
theorem isSolvable_comap (f : L →ₗ⁅R⁆ Q) [IsSolvable f.ker] (J : LieIdeal R Q) [IsSolvable J] :
    IsSolvable (J.comap f) := by
  let p := preimageLieHom f J
  let e : p.ker →ₗ⁅R⁆ f.ker :=
    { toLinearMap := ((J.comap f).incl.toLinearMap.comp p.ker.incl.toLinearMap).codRestrict
        f.ker.toSubmodule (fun x ↦ LieHom.mem_ker.mpr <| congrArg (fun z : J ↦ (z : Q)) (LieHom.mem_ker.mp x.property))
      map_lie' := fun {_ _} ↦ rfl }
  have : IsSolvable p.ker := Function.Injective.lieAlgebra_isSolvable (f := e)
    (fun _ _ h ↦ Subtype.ext <| Subtype.ext (congrArg (fun z : f.ker ↦ (z : L)) h))
  exact isSolvable_of_ker R p

/-- Pulling back `radical R Q` along a surjection with solvable kernel recovers
`radical R L`. Both inclusions use the largest-solvable-ideal property. -/
theorem comap_radical_of_surjective [IsNoetherian R L] [IsNoetherian R Q]
    (f : L →ₗ⁅R⁆ Q) (hf : Function.Surjective f) [IsSolvable f.ker] :
    (radical R Q).comap f = radical R L := by
  apply le_antisymm ((LieAlgebra.LieIdeal.solvable_iff_le_radical R L _).mp (isSolvable_comap f _))
  let I := radical R L
  have him : IsSolvable (I.map f) := by
    let p : I →ₗ⁅R⁆ I.map f :=
      { toLinearMap := (f.toLinearMap.comp I.incl.toLinearMap).codRestrict (I.map f).toSubmodule
          (fun x ↦ LieIdeal.mem_map (f := f) x.property)
        map_lie' := fun {x y} ↦ Subtype.ext (f.map_lie (x : L) (y : L)) }
    have hp : Function.Surjective p := by
      intro y
      obtain ⟨x,hxy⟩ := LieIdeal.mem_map_of_surjective (I := I) hf y.property
      exact ⟨x, Subtype.ext hxy⟩
    exact hp.lieAlgebra_isSolvable
  have hle := (LieAlgebra.LieIdeal.solvable_iff_le_radical R Q _).mp him
  exact (LieIdeal.map_le_iff_le_comap).mp hle

/-- The Lie homomorphism projecting `L` onto the quotient `L ⧸ I`. -/
def quotientLieHom (I : LieIdeal R L) : L →ₗ⁅R⁆ L ⧸ I where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' := fun {x y} ↦ LieSubmodule.Quotient.mk_bracket I x y

/-- The projection onto `L ⧸ I` has kernel `I`. -/
theorem quotientLieHom_ker (I : LieIdeal R L) : (quotientLieHom I).ker = I := by
  ext x
  change LieSubmodule.Quotient.mk (N := I) x = 0 ↔ x ∈ I
  exact LieSubmodule.Quotient.mk_eq_zero'

/-- The quotient `L ⧸ radical R L` has zero solvable radical (Kirillov, Theorem 5.40). -/
theorem quotient_radical_hasTrivialRadical [IsNoetherian R L] :
    HasTrivialRadical R (L ⧸ radical R L) := by
  let I := radical R L
  let p := quotientLieHom I
  have hp : Function.Surjective p := fun y ↦ LieSubmodule.Quotient.surjective_mk' I y
  have : IsSolvable p.ker := by rw [show p.ker = I from quotientLieHom_ker I]; infer_instance
  constructor
  apply eq_bot_iff.mpr
  intro y hy
  obtain ⟨x,rfl⟩ := hp y
  have hx : x ∈ (radical R (L ⧸ I)).comap p := hy
  rw [comap_radical_of_surjective p hp] at hx
  change LieSubmodule.Quotient.mk (N := I) x = 0
  exact LieSubmodule.Quotient.mk_eq_zero'.mpr hx

/-- If `I` is solvable and `L ⧸ I` has zero solvable radical, then `I = radical R L`. -/
theorem eq_radical_of_quotient_hasTrivialRadical [IsNoetherian R L] (I : LieIdeal R L)
    [IsSolvable I] [HasTrivialRadical R (L ⧸ I)] : I = radical R L := by
  let p := quotientLieHom I
  have hp : Function.Surjective p := fun y ↦ LieSubmodule.Quotient.surjective_mk' I y
  have : IsSolvable p.ker := by rw [show p.ker = I from quotientLieHom_ker I]; infer_instance
  rw [← comap_radical_of_surjective p hp, radical_eq_bot]
  exact (quotientLieHom_ker I).symm
open LieModule

attribute [local instance 100] LieRing.ofAssociativeRing
/-- If the derived ideal `[L,L]` is solvable in degree `k`, then `L` is solvable in degree `k+1`. -/
theorem isSolvable_of_isSolvable_derived (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [IsSolvable (derivedSeries R L 1)] : IsSolvable L := by
  obtain ⟨k,hk⟩ := IsSolvable.solvable R (derivedSeries R L 1)
  apply (isSolvable_iff R L).mpr
  exact ⟨k+1, (derivedSeriesOfIdeal_add (⊤ : LieIdeal R L) k 1).trans
    ((LieIdeal.derivedSeries_eq_bot_iff _ _).mp hk)⟩

/-- If a faithful finite-dimensional representation has zero trace form on
`[L,L] × [L,L]`, then `L` is solvable. Cartan's nilpotence criterion applied to
the derived ideal makes the second derived ideal nilpotent (Kirillov, Lemma 5.55). -/
theorem isSolvable_of_derived_traceForm_eq_zero (K L M : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Module.Finite K M] [IsFaithful K L M]
    (h : ∀ x ∈ derivedSeries K L 1, ∀ y ∈ derivedSeries K L 1, traceForm K L M x y = 0) :
    IsSolvable L := by
  let D := derivedSeries K L 1
  have hD : traceForm K D M = 0 := by
    ext x y
    exact h x x.property y y.property
  let DD := derivedSeries K D 1
  have hn := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hD
  let f := toEnd K DD M
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext ∘ Subtype.ext
    exact (LieModule.IsFaithful.injective_toEnd (R := K) (L := L) (M := M)) hxy
  have : LieRing.IsNilpotent f.range := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := K)).mpr
    rintro ⟨_,⟨x,rfl⟩⟩
    exact LieAlgebra.isNilpotent_ad_of_isNilpotent ((LieModule.isNilpotent_iff_forall' (R := K)).mp hn x)
  have : LieRing.IsNilpotent DD := Function.Injective.lieAlgebra_isNilpotent (f := f.rangeRestrict)
    (fun _ _ hxy ↦ hi (congrArg (fun t : f.range ↦ (t : Module.End K M)) hxy))
  have : IsSolvable D := isSolvable_of_isSolvable_derived K D
  exact isSolvable_of_isSolvable_derived K L
end CatLib.LieTheory
