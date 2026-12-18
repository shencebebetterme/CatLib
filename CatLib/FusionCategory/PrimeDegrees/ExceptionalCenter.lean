/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:07:46 +08:00
-/
module

public import CatLib.FusionCategory.PrimeDegrees.Exceptions

/-! # Fermion pairs and simple dimensions at exceptional orders -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDegrees
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open ClosedSimpleClasses FusionSeries
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 950000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C] {p : ℕ}
open FusionCenter

variable {n m : ℕ} (int : IsIntegralFusion (C := C) k)
  (tr : ∀ i : SimpleClass C, IsTensorInvertible i.rep → ∀ Y, Centralizes i.rep Y)
  (no : ¬ HasNontrivialTannakianSubcategory k C)
  (ex : Exceptional n) (dvd : m ∣ n)
  (size : fusionGlobalFPDim (C := C) k = m)
  (bound : ∀ i : SimpleClass C, ∀ d : ℕ, fusionFPDim k i.rep = d → d^2 ∣ n)
  (large : 2 < m)

include int tr no ex dvd size bound large in
theorem exceptional_center : IsSlightlyDegenerate k C := by
  let := SimpleClass.fintype k C
  let Z := (⊤ : ClosedSimpleClasses k C).centralizer
  have le := small_symmetric no Z (centralizer_antitone le_top)
  have ne : Z ≠ ClosedSimpleClasses.trivial k := by
    intro eq
    have nd := (isMugerNondegenerate_iff_centralizer_top k).mpr eq
    choose d _ hd using fun i => int.exists_pos_nat i
    let u := fusionUnitClass (C := C) k
    have one : d u = 1 := by
      have a := hd u
      rw [fusionFPDim_iso k (fusionUnitClassRepIso k),fusionFPDim_unit] at a
      exact_mod_cast a.symm
    have sum : m = ∑ i, d i ^ 2 := by
      have e := fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))
      simp only [size,Equiv.refl_apply,hd] at e
      exact_mod_cast e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),one,one_pow] at sum
    apply ex.no_sum dvd (by omega) d _ sum
    intro i hi
    have inv : ¬ IsTensorInvertible i.rep :=
      fun t => Finset.ne_of_mem_erase hi ((isMugerNondegenerate_iff k).mp nd i fun j => tr i t _)
    have r : d i ^ 2 ≤ ∑ j ∈ Finset.univ.erase u, d j ^ 2 :=
      Finset.single_le_sum (f := fun j => d j ^ 2) (fun _ _ => Nat.zero_le _) hi
    have mn := Nat.le_of_dvd (show 0 < n by rcases ex with rfl|rfl|rfl|rfl <;> decide) dvd
    refine ⟨fun h => inv (tensorInvertible_of_fusionFPDim_sq k i
      (by rw [hd,h,Nat.cast_one,one_pow])),?_,by omega,bound _ _ (hd i)⟩
    intro pr
    obtain ⟨S,big,s⟩ := exists_symmetric_of_prime_power_simple_of_charZero k nd int pr
      (by decide : 0 < 1) i (by rw [pow_one,hd])
    have small := small_symmetric no S s
    have sub : S ≤ invertibles k C := S.pointed_iff_le_invertibles.mp
      ((S.integral_of_ambient int).pointed_of_small (small.trans_lt (by norm_num)))
    apply big.not_ge
    rw [← eq]
    exact fun j hj X _ => tr j (sub hj) X
  have gt := strictMono_fpDim (lt_of_le_of_ne Z.trivial_le (Ne.symm ne))
  rw [fpDim_trivial] at gt
  obtain ⟨r,_,d⟩ := (Z.integral_of_ambient int).globalFPDim_nat
  change Z.fpDim = r at d
  rw [d] at gt le
  have two : Z.fpDim = 2 := by
    have lo : 1 < r := by exact_mod_cast gt
    have hi : r ≤ 2 := by exact_mod_cast le
    rw [d,show r = 2 by omega]; norm_num
  unfold Z at two
  rw [centralizer,property_top] at two
  exact (slight_or_tannakian_of_center_two (k := k) (C := C) two).resolve_right no

theorem pair_bound (s : SuperCenter k C) (i : SimpleClass C)
    (ni : fusionFPDim k i.rep ≠ 1) :
    2 * fusionFPDim k i.rep ^ 2 < fusionGlobalFPDim (C := C) k := by
  let := SimpleClass.fintype k C
  let L := s.F.obj (SVec.oddLine k)
  let h := (SVec.oddLine_invertible k).map s.F
  let : (tensorLeft L).IsEquivalence := h.isEquivalence_tensorLeft
  let : Simple (L ⊗ i.rep) := simple_obj (tensorLeft L) i.rep
  let j := SimpleClass.of (L ⊗ i.rep)
  have ne : j ≠ i := by
    intro e
    exact SVec.oddLine_tensor_not_iso k s.F i.rep
      ((s.transparent L).mp (s.F.obj_mem_essImage _) _) ⟨(SimpleClass.repOfIso _).symm ≪≫
        eqToIso (congrArg SimpleClass.rep e)⟩
  let d (a : SimpleClass C) := fusionFPDim k a.rep
  have dl : fusionFPDim k L = 1 := by
    rw [show fusionFPDim k L = _ from fusionFPDim_map k s.F
      (fun V W => (Functor.Monoidal.μIso _ V W).symm) (Functor.Monoidal.εIso _).symm (SVec.oddLine k),
      SVec.oddLine_fpDim]
  have e : d j = d i := by
    unfold d j
    rw [fusionFPDim_iso k (SimpleClass.repOfIso _),fusionFPDim_tensor,dl,one_mul]
  let u := fusionUnitClass (C := C) k
  have one : d u = 1 := by unfold d u; rw [fusionFPDim_iso k (fusionUnitClassRepIso k),fusionFPDim_unit]
  have iu : i ≠ u := fun t => ni ((congrArg d t).trans one)
  have ju : j ≠ u := fun t => ni (e.symm.trans ((congrArg d t).trans one))
  have le : ∑ a ∈ ({j,i,u} : Finset _), d a ^ 2 ≤ ∑ a, d a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simp [ne,ju] : j ∉ ({i,u} : Finset _)),
    Finset.sum_insert (by simp [iu] : i ∉ ({u} : Finset _)),Finset.sum_singleton,e,one] at le
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  change 2 * d i ^ 2 < ∑ a, d a ^ 2
  linarith

end CatLib.PrimeDegrees
