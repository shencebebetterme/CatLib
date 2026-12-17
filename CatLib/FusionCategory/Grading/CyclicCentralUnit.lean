/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:01:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CentralUnitExtension
public import CatLib.FusionCategory.Grading.SolvableSubquotients
public import CatLib.FusionCategory.Dimension.DimensionOne
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The last nontrivial cyclic extension and the central unit

A nontrivial cyclic tower has a last nontrivial layer. A character
nontrivial on one of its degrees produces a nonidentity monoidal
automorphism of the identity, hence a nontrivial invertible object
in the Drinfeld center. This is the first step of EGNO 9.8.5(iii).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory TensorIdentityAut GrothendieckRing
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
include k in
/-- Remove any trivial final layers. -/
theorem CyclicallyNilpotentSubcategory.last_layer {Q : ObjectProperty C}
    (h : CyclicallyNilpotentSubcategory Q) (nt : ¬ Q ≤ IsSumOfTensorUnits) :
    ∃ P : ObjectProperty C, IsTensorSubcategory P ∧ IsCyclicFusionExtension P Q ∧ ¬ Q ≤ P := by
  induction h with
  | trivial => exact (nt (tensorSerreClosure_unit k).le).elim
  | @extension P Q prev hq grade ih =>
    by_cases le : Q ≤ P
    · rw [le_antisymm le grade.1]
      exact ih (fun e => nt (le.trans e))
    · exact ⟨P,prev.isTensor,grade,le⟩

variable [CharZero k]
include k in
/-- A character of the last layer gives a monoidal automorphism
of the identity nontrivial on a simple outside its neutral component. -/
theorem CyclicallyNilpotentSubcategory.exists_automorphism
    (h : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C))
    (nt : fusionGlobalFPDim (C := C) k ≠ 1) : ∃ s : TensorIdentityAut C, s ≠ 1 := by
  have ne : ¬ (⊤ : ObjectProperty C) ≤ IsSumOfTensorUnits :=
    fun e => nt ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits k).mpr fun X => e X True.intro)
  obtain ⟨P,hp,grade,np⟩ := h.last_layer k ne
  obtain ⟨_,n,hn,d,_,neutral,mul⟩ := grade
  let : NeZero n := ⟨hn.ne'⟩
  have ex : ∃ i : SimpleClass C, d ⟨i,True.intro⟩ ≠ 0 := by
    by_contra! all
    apply np
    intro X _
    exact (hp.iff_support k _).mpr fun i _ => (neutral _).mpr (all i)
  obtain ⟨x,hx⟩ := ex
  obtain ⟨χ,hχ⟩ := ZMod.exists_monoidHom_apply_ne_one
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n) hx
  let ss := IsMultifusionCategory.semisimple (C := C) (k := k)
  let γ : SemisimpleGrading k C kˣ := {
    degree i := χ (Multiplicative.ofAdd (d ⟨i,True.intro⟩))
    mul_degree i j l nz := by
      have a := mul ⟨i,True.intro⟩ ⟨j,True.intro⟩ ⟨l,True.intro⟩
        ((composition_coeff_ne_zero_iff k ss i j l).mp nz)
      rw [a]
      exact map_mul χ _ _ }
  let f := γ.lift _
  let e := characterEquiv k ss
  refine ⟨e.symm f, fun s => hχ ?_⟩
  have eq : f = 1 := by rw [← e.apply_symm_apply f,s,map_one]
  exact (γ.lift_degree _ x).symm.trans (by change f _ = _; rw [eq]; rfl)

/-- A nontrivial cyclically nilpotent category has a nontrivial central
invertible object. Its image in the underlying category is the unit. -/
theorem CyclicallyNilpotentSubcategory.exists_central_invertible
    (h : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C))
    (nt : fusionGlobalFPDim (C := C) k ≠ 1) :
    ∃ Z : Center C, IsTensorInvertible Z ∧ ¬ Nonempty (Z ≅ 𝟙_ (Center C)) := by
  obtain ⟨s,ne⟩ := h.exists_automorphism k nt
  refine ⟨s.centralUnit,⟨(s⁻¹).centralUnit,⟨?_⟩,⟨?_⟩⟩,?_⟩
  · refine centralUnitMulIso _ _ ≪≫ ?_
    rw [mul_inv_cancel]
    exact centralUnitOneIso
  · refine centralUnitMulIso _ _ ≪≫ ?_
    rw [inv_mul_cancel]
    exact centralUnitOneIso
  · rintro ⟨e⟩
    exact ne (eq_of_centralUnit_iso (k := k) s 1 (e ≪≫ centralUnitOneIso.symm))

end CatLib
