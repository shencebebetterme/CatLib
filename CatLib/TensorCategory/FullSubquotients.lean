/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:12:57 +08:00
-/
module

public import CatLib.TensorCategory.InjectiveDimension
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition

/-! # The subquotient image of a full tensor functor

For an embedding as in EGNO 6.3.1 the essential image is already closed
under taking subquotients. This identifies the two image notions in the
fully faithful case of EGNO 6.3.5, without assuming finiteness of the target.
-/

@[expose] public section
namespace CatLib.IsTensorFunctor
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] (F : C ⥤ D)
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full]

include k

/-- A proper subobject is killed by a simple quotient. Fullness lifts that
quotient, so the subobject factors through the image of a shorter object. -/
theorem essImage_of_mono {X : C} {Y : D} (i : Y ⟶ F.obj X) [Mono i] : F.essImage Y := by
  let q := toQuasiTensorStructure k F
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  generalize hn : s.length = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases iso : IsIso i
    · exact ⟨X, ⟨(asIso i).symm⟩⟩
    obtain ⟨Z, sz, p, ep, kill⟩ :=
      (LocallyFinite.finite_length (k := k) _).some.exists_simple_quotient_killing i iso
    have np : p ≠ 0 := fun h => Simple.not_isZero Z (IsZero.of_epi_eq_zero p h)
    obtain ⟨S, ss, ⟨e⟩⟩ := q.simple_quotient_image k (fun U _ => simple_obj_of_full k F U) p np
    let g := F.preimage (p ≫ e.inv)
    have eg : F.map g = p ≫ e.inv := F.map_preimage _
    have epi : Epi g := F.epi_of_epi_map (by rw [eg]; infer_instance)
    have ex : (ShortComplex.mk _ _ (kernel.condition g)).ShortExact :=
      { exact := ShortComplex.exact_kernel g }
    have mapped := q.exactSeq _ ex
    have := mapped.mono_f
    have zero : i ≫ F.map g = 0 := by rw [eg, ← Category.assoc, kill, zero_comp]
    obtain ⟨j, hj⟩ := mapped.exact.lift' i zero
    have mj := mono_of_mono_fac hj
    have proper : ¬ IsIso (kernel.ι g) := fun h => Simple.not_isZero S (ex.isIso_f_iff.mp h)
    obtain ⟨t, ht⟩ := s.exists_shorter_of_mono (kernel.ι g) proper
    exact ih _ (ht.trans_eq hn) j t rfl

/-- Lift the kernel of the quotient to the source and take its cokernel there. -/
theorem essImage_of_epi {X : C} {Y : D} (p : F.obj X ⟶ Y) [Epi p] : F.essImage Y := by
  obtain ⟨K, ⟨e⟩⟩ := essImage_of_mono k F (kernel.ι p)
  let f := F.preimage (e.hom ≫ kernel.ι p)
  have eq : F.map f = e.hom ≫ kernel.ι p := F.map_preimage _
  have mono : Mono f := F.mono_of_mono_map (by rw [eq]; infer_instance)
  have ex : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  have target : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have mapped := (toQuasiTensorStructure k F).exactSeq _ ex
  let a : Arrow.mk (F.map f) ≅ Arrow.mk (kernel.ι p) :=
    Arrow.isoMk e (Iso.refl _) (by simpa using eq.symm)
  exact ⟨cokernel f, ⟨CokernelCofork.mapIsoOfIsColimit mapped.gIsCokernel target.gIsCokernel a⟩⟩

/-- For a fully faithful tensor functor from a finite tensor category the
subquotient image of EGNO Definition 1.8.18 coincides with the essential image. -/
theorem subquotientImage_iff (Y : D) : subquotientImage F Y ↔ F.essImage Y := by
  constructor
  · rintro ⟨X, U, i, p, mi, ep⟩
    obtain ⟨A, ⟨e⟩⟩ := essImage_of_mono k F i
    exact essImage_of_epi k F (e.hom ≫ p)
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨X, _, 𝟙 _, e.hom, inferInstance, inferInstance⟩

end CatLib.IsTensorFunctor
