/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:42:56 +08:00
-/
module

public import CatLib.GroupTheory.ScalarCohomologyEquiv
public import CatLib.GroupTheory.AssociatorMap

/-! # Changing universes in scalar group cohomology

An isomorphism of groups and a change of coefficients can move between
different universes. The two bar complexes then use different lifts of ℤ.
Their additive maps on cochains still commute with the differentials.
This gives a single change of universe for associators and their obstructions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
universe u v
variable {G A : Type u} {H B : Type v} [Group G] [Group H] [CommGroup A] [CommGroup B]

namespace ScalarCohomology
variable (e : G →* H) (f : B →* A)

/-- Pull the labels back along e and apply f to each coefficient. -/
def cochainMap (n : ℕ) :
    ((Fin n → H) → Additive B) →+ ((Fin n → G) → Additive A) where
  toFun z p := MonoidHom.toAdditive f (z (e ∘ p))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem d_cochainMap (n : ℕ) (z : (Fin n → H) → Additive B) :
    inhomogeneousCochains.d (trivialAssociatorCoefficients G A) n (cochainMap e f n z) =
      cochainMap e f (n+1) (inhomogeneousCochains.d (trivialAssociatorCoefficients H B) n z) := by
  funext p
  change (inhomogeneousCochains.d (trivialAssociatorCoefficients G A) n).hom _ p =
    MonoidHom.toAdditive f ((inhomogeneousCochains.d (trivialAssociatorCoefficients H B) n).hom
      z (e ∘ p))
  erw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((-1 : ULift.{u} ℤ) ^ (j.val + 1)) •
      MonoidHom.toAdditive f (z (e ∘ Fin.contractNth j (· * ·) p)) = _
  rw [Fin.comp_contractNth (· * ·) (· * ·) (map_mul e)]
  exact (map_zsmul (MonoidHom.toAdditive f) ((-1 : ℤ) ^ (j.val + 1)) _).symm

/-- Pullback on cocycles, at the level of the original bar complex. -/
def cyclesMap (n : ℕ) : cocycles (trivialAssociatorCoefficients H B) n →+
    cocycles (trivialAssociatorCoefficients G A) n :=
  let V := trivialAssociatorCoefficients H B
  let W := trivialAssociatorCoefficients G A
  let g (x : cocycles V n) := cocyclesMk (A := W) (cochainMap e f n (iCocycles V n x))
    (by
      have h : inhomogeneousCochains.d V n (iCocycles V n x) = 0 := by
        rw [← inhomogeneousCochains.d_def]
        exact ConcreteCategory.congr_hom ((inhomogeneousCochains V).iCycles_d n (n+1)) x
      rw [d_cochainMap, h, map_zero])
  have hg (x : cocycles V n) : iCocycles W n (g x) = cochainMap e f n (iCocycles V n x) := by
    unfold g
    erw [iCocycles_mk]
  have hi := (ModuleCat.mono_iff_injective (iCocycles W n)).mp inferInstance
  { toFun := g
    map_zero' := hi (by simp only [hg, map_zero])
    map_add' x y := hi (by simp only [hg, map_add]) }

theorem i_cyclesMap (n : ℕ) (x : cocycles (trivialAssociatorCoefficients H B) n) :
    iCocycles (trivialAssociatorCoefficients G A) n (cyclesMap e f n x) =
      cochainMap e f n (iCocycles (trivialAssociatorCoefficients H B) n x) :=
  by
    unfold cyclesMap
    dsimp
    erw [iCocycles_mk]

theorem cyclesMap_zero (n : ℕ) (x : cocycles (trivialAssociatorCoefficients H B) n)
    (hx : π (trivialAssociatorCoefficients H B) n x = 0) :
    π (trivialAssociatorCoefficients G A) n (cyclesMap e f n x) = 0 := by
  let V := trivialAssociatorCoefficients H B
  let W := trivialAssociatorCoefficients G A
  cases n with
  | zero =>
    have hi : Function.Injective (π V 0) := (ModuleCat.mono_iff_injective
      (CochainComplex.isoHomologyπ₀ (inhomogeneousCochains V)).hom).mp inferInstance
    rw [hi (hx.trans (map_zero _).symm), map_zero, map_zero]
  | succ n =>
    obtain ⟨z, hz⟩ := (cohomologyClass_eq_iff_boundary n x 0).mp (hx.trans (map_zero _).symm)
    rw [← map_zero (π W (n+1)).hom, cohomologyClass_eq_iff_boundary n]
    refine ⟨cochainMap e f n z, ?_⟩
    rw [d_cochainMap, hz, i_cyclesMap, map_zero, sub_zero, map_zero, sub_zero]

/-- Descend the change of labels and coefficients to cohomology. -/
def map (n : ℕ) : groupCohomology (trivialAssociatorCoefficients H B) n →+
    groupCohomology (trivialAssociatorCoefficients G A) n :=
  let V := trivialAssociatorCoefficients H B
  let W := trivialAssociatorCoefficients G A
  AddMonoidHom.liftOfSurjective (π V n).hom.toAddMonoidHom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    ⟨(π W n).hom.toAddMonoidHom.comp (cyclesMap e f n), fun x hx => cyclesMap_zero e f n x hx⟩

theorem map_π (n : ℕ) (x : cocycles (trivialAssociatorCoefficients H B) n) :
    map e f n (π (trivialAssociatorCoefficients H B) n x) =
      π (trivialAssociatorCoefficients G A) n (cyclesMap e f n x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The image of the class of a specified cocycle. -/
theorem map_mk {n : ℕ} {z : (Fin n → H) → Additive B} {w : (Fin n → G) → Additive A}
    (hz : inhomogeneousCochains.d (trivialAssociatorCoefficients H B) n z = 0)
    (hw : inhomogeneousCochains.d (trivialAssociatorCoefficients G A) n w = 0)
    (h : ∀ p, MonoidHom.toAdditive f (z (e ∘ p)) = w p) :
    map e f n (π _ n (cocyclesMk (A := trivialAssociatorCoefficients H B) z hz)) =
      π _ n (cocyclesMk (A := trivialAssociatorCoefficients G A) w hw) := by
  rw [map_π]
  apply congrArg (π _ n)
  apply (ModuleCat.mono_iff_injective (iCocycles _ n)).mp inferInstance
  erw [i_cyclesMap, iCocycles_mk, iCocycles_mk]
  exact funext h

theorem map_symm_map (i : G ≃* H) (j : B ≃* A) (n : ℕ)
    (x : groupCohomology (trivialAssociatorCoefficients H B) n) :
    map i.symm.toMonoidHom j.symm.toMonoidHom n (map i.toMonoidHom j.toMonoidHom n x) = x := by
  refine groupCohomology_induction_on x fun z => ?_
  rw [map_π, map_π]
  apply congrArg (π _ n)
  apply (ModuleCat.mono_iff_injective (iCocycles _ n)).mp inferInstance
  rw [i_cyclesMap, i_cyclesMap]
  funext p
  let w : (Fin n → H) → Additive B := iCocycles _ n z
  change j.symm (j (w (i ∘ i.symm ∘ p)).toMul) = (w p).toMul
  rw [j.symm_apply_apply, show i ∘ i.symm ∘ p = p from funext fun t => i.apply_symm_apply (p t)]

/-- Cocycles and their classes can be transported across universes by
simultaneously identifying the groups and their scalar coefficients. -/
def equiv (i : G ≃* H) (j : B ≃* A) (n : ℕ) :
    groupCohomology (trivialAssociatorCoefficients H B) n ≃+
      groupCohomology (trivialAssociatorCoefficients G A) n where
  toFun := map i.toMonoidHom j.toMonoidHom n
  invFun := map i.symm.toMonoidHom j.symm.toMonoidHom n
  left_inv := map_symm_map i j n
  right_inv := map_symm_map i.symm j.symm n
  map_add' := map_add _

end ScalarCohomology

section Lift
variable {K : Type (max u v)} [Group K]

/-- Scalar cohomology with coefficients lifted to the universe of the group. -/
abbrev scalarCohomologyULift (K : Type (max u v)) [Group K] (A : Type u) [CommGroup A] (n : ℕ) :=
  groupCohomology (trivialAssociatorCoefficients K (ULift.{max u v} A)) n

/-- Pull back a group in a larger universe to a small model and lower the
lifted coefficient group in the same step. -/
def scalarULiftEquiv (A : Type u) [CommGroup A] (e : G ≃* K) (n : ℕ) :
    groupCohomology (trivialAssociatorCoefficients K (ULift.{max u v} A)) n ≃+
      groupCohomology (trivialAssociatorCoefficients G A) n :=
  ScalarCohomology.equiv e MulEquiv.ulift n

theorem scalarULiftEquiv_apply (e : G ≃* K) (n : ℕ)
    (x : groupCohomology (trivialAssociatorCoefficients K (ULift.{max u v} A)) n) :
    scalarULiftEquiv A e n x = ScalarCohomology.map e.toMonoidHom
      MulEquiv.ulift.toMonoidHom n x := rfl

theorem IsAssociatorCocycle.uliftEquiv_class {ω : K → K → K → ULift.{max u v} A}
    (h : IsAssociatorCocycle ω) (e : G ≃* K) :
    scalarULiftEquiv A e 3 h.cohomologyClass =
      ((h.comap e.toMonoidHom).map MulEquiv.ulift.toMonoidHom).cohomologyClass := by
  rw [scalarULiftEquiv_apply]
  unfold IsAssociatorCocycle.cohomologyClass
  refine ScalarCohomology.map_mk (z := cochain₃ ω)
    (w := cochain₃ (fun a b c => (ω (e a) (e b) (e c)).down))
    e.toMonoidHom (MulEquiv.ulift : ULift.{max u v} A ≃* A).toMonoidHom _ _ (fun _ => rfl)

theorem IsFourCocycle.uliftEquiv_class {ω : K → K → K → K → ULift.{max u v} A}
    (h : IsFourCocycle ω) (e : G ≃* K) :
    scalarULiftEquiv A e 4 h.cohomologyClass =
      ((h.comap e.toMonoidHom).map MulEquiv.ulift.toMonoidHom).cohomologyClass := by
  rw [scalarULiftEquiv_apply]
  unfold IsFourCocycle.cohomologyClass
  refine ScalarCohomology.map_mk (z := cochain₄ ω)
    (w := cochain₄ (fun a b c d => (ω (e a) (e b) (e c) (e d)).down))
    e.toMonoidHom (MulEquiv.ulift : ULift.{max u v} A ≃* A).toMonoidHom _ _ (fun _ => rfl)

theorem IsFourCocycle.ulift_class_eq_zero_iff {ω : K → K → K → K → ULift.{max u v} A}
    (h : IsFourCocycle ω) (e : G ≃* K) :
    h.cohomologyClass = 0 ↔
      ((h.comap e.toMonoidHom).map MulEquiv.ulift.toMonoidHom).cohomologyClass = 0 := by
  rw [← h.uliftEquiv_class e, EmbeddingLike.map_eq_zero_iff]

/-- If a large group already has an A-valued associator, lifting coefficients
and then passing to the small model just pulls back its labels. -/
theorem IsAssociatorCocycle.uliftEquiv_class_up {ω : K → K → K → A}
    (h : IsAssociatorCocycle ω) (e : G ≃* K) :
    scalarULiftEquiv A e 3 (h.map MulEquiv.ulift.symm.toMonoidHom).cohomologyClass =
      (h.comap e.toMonoidHom).cohomologyClass := by
  rw [IsAssociatorCocycle.uliftEquiv_class]

theorem IsFourCocycle.uliftEquiv_class_up {ω : K → K → K → K → A}
    (h : IsFourCocycle ω) (e : G ≃* K) :
    scalarULiftEquiv A e 4 (h.map MulEquiv.ulift.symm.toMonoidHom).cohomologyClass =
      (h.comap e.toMonoidHom).cohomologyClass := by
  rw [IsFourCocycle.uliftEquiv_class]

open ScalarCohomology in
/-- The identification is compatible with changing the small model. -/
theorem scalarULiftEquiv_trans {J : Type u} [Group J] (i : J ≃* G) (e : G ≃* K) (n : ℕ)
    (x : groupCohomology (trivialAssociatorCoefficients K (ULift.{max u v} A)) n) :
    scalarPullbackEquiv A i n (scalarULiftEquiv A e n x) =
      scalarULiftEquiv A (i.trans e) n x := by
  refine groupCohomology_induction_on x fun z => ?_
  rw [scalarPullbackEquiv_apply, scalarULiftEquiv_apply, scalarULiftEquiv_apply, map_π, map_π]
  let V := trivialAssociatorCoefficients G A
  let W := trivialAssociatorCoefficients J A
  let y := cyclesMap e.toMonoidHom MulEquiv.ulift.toMonoidHom n z
  let φ : Rep.res i.toMonoidHom V ⟶ W := 𝟙 _
  change groupCohomology.map (A := V) i.toMonoidHom φ n (π V n y) = _
  rw [π_map_apply]
  apply congrArg (π W n)
  apply (ModuleCat.mono_iff_injective (iCocycles W n)).mp inferInstance
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := V) i.toMonoidHom φ) n) y
  change iCocycles W n (cocyclesMap i.toMonoidHom φ n y) =
    (cochainsMap (A := V) i.toMonoidHom φ).f n (iCocycles V n y) at h
  rw [h]
  unfold y
  erw [i_cyclesMap, i_cyclesMap]
  rfl

end Lift
end CatLib
