/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:10:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BurnsideSubcategory
public import CatLib.FusionCategory.MugerDecomposition
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.Dimension.Subcategory

/-! # A nontrivial symmetric subcategory from a prime-power dimension

In a nondegenerate category a nondegenerate subcategory and its
centralizer factor every simple. Induction on the number of simples
therefore carries a noninvertible prime-power dimension to a degenerate
subcategory. A nontrivial transparent simple of that subcategory
generates the required symmetric subcategory (EGNO 9.15.2).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false

section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

/-- A self-centralizing non-vacuum simple generates a nontrivial symmetric
fusion subcategory. -/
theorem exists_symmetric_of_centralizes_self (i : SimpleClass C) (nonunit : i ≠ fusionUnitClass k)
    (hc : Centralizes i.rep i.rep) : ∃ S : Sub, ClosedSimpleClasses.trivial k < S ∧ S ≤ S.centralizer := by
  let P : ObjectProperty C := fun X => X = i.rep
  let D := tensorSerreClosure P
  let hD : IsTensorSubcategory D := tensorSerreClosure_isTensor _
  let S := hD.simpleClasses (k := k)
  have eq : S.property = D := hD.simpleClasses_property
  have mem : S.mem i := (S.simple_rep i).mp (eq ▸ (show D i.rep from fun _ _ _ h => h i.rep rfl))
  refine ⟨S,lt_of_le_of_ne S.trivial_le (fun same => nonunit (show (ClosedSimpleClasses.trivial k).mem i from same ▸ mem)),?_⟩
  apply (ClosedSimpleClasses.property_le_iff ..).mp
  rw [ClosedSimpleClasses.centralizer,centralizerClasses_property,eq,
    show braidedCentralizer D = _ from braidedCentralizer_tensorSerreClosure (k := k) P]
  let T := centralizerClasses k P
  rw [←centralizerClasses_property k P]
  intro X hx
  apply hx T.property T.isTensor (T.isTensor.serre k)
  rintro _ rfl
  exact (T.simple_rep i).mpr (show T.mem i from fun _ h => h ▸ hc)

private theorem exists_simple_of_degenerate_subcategory (S : Sub) (notnd : ¬ IsMugerNondegenerate S.Category) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass k ∧ Centralizes i.rep i.rep := by
  by_contra! no
  apply notnd
  apply S.nondegenerate_iff_inf_centralizer.mpr
  apply le_antisymm _ (ClosedSimpleClasses.trivial_le _)
  intro i mem
  by_contra nu
  exact no i nu (mem.2 _ ((S.simple_rep i).mpr mem.1))

private theorem lift_self_centralizing (S : Sub) (j : SimpleClass S.Category)
    (nu : j ≠ fusionUnitClass k) (h : Centralizes j.rep j.rep) :
    ∃ i : SimpleClass C, i ≠ fusionUnitClass k ∧ Centralizes i.rep i.rep := by
  let i := (S.simpleEquiv j).val
  refine ⟨i,fun eq => nu (S.simpleEquiv.injective (Subtype.ext (eq.trans S.unit_label.symm))),?_⟩
  let e := S.underlyingRepIso j
  have amb : Centralizes j.rep.obj j.rep.obj := congrArg S.property.ι.map h
  exact ((amb.of_mono_right e.hom).symm.of_mono_right e.hom)

omit [IsAlgClosed k] in
/-- A proper fusion subcategory has fewer simple isomorphism classes than
the ambient category. This gives a natural measure for categorical induction. -/
theorem ClosedSimpleClasses.rank_lt_of_lt_top (S : Sub) (lt : S < ⊤) [Fintype (SimpleClass S.Category)] :
    Fintype.card (SimpleClass S.Category) < Fintype.card (SimpleClass C) := by
  classical
  have missing : ∃ i, ¬S.mem i := by
    by_contra! all
    exact lt.ne (top_unique fun i _ => all i)
  obtain ⟨i,hi⟩ := missing
  rw [Fintype.card_congr S.simpleEquiv]
  exact Fintype.card_subtype_lt hi

end

universe v u

private theorem primePower_self_centralizing (n : ℕ) (p : ℕ) (hp : p.Prime) :
    ∀ {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)],
    Fintype.card (SimpleClass C) = n → IsMugerNondegenerate C → IsIntegralFusion (C := C) ℂ →
    ∀ (i : SimpleClass C) {e : ℕ}, 0 < e → fusionFPDim ℂ i.rep = (p^e : ℕ) →
    ∃ j : SimpleClass C, j ≠ fusionUnitClass ℂ ∧ Centralizes j.rep j.rep := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C _ _ _ rank nd integral i e he hi
    obtain ⟨S,nontriv,proper⟩ := exists_proper_of_simple_prime_power nd integral hp he i hi
    by_cases ns : IsMugerNondegenerate S.Category
    · let := BraidedFusionCategory.ofExisting ℂ S.Category
      let := BraidedFusionCategory.ofExisting ℂ S.centralizer.Category
      let := SimpleClass.fintype ℂ S.Category
      let := SimpleClass.fintype ℂ S.centralizer.Category
      have cp : S.centralizer < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro top
        have le := (ClosedSimpleClasses.le_centralizer_iff S.centralizer S).mp (le_refl S.centralizer)
        rw [top,(isMugerNondegenerate_iff_centralizer_top ℂ).mp nd] at le
        exact nontriv.not_ge le
      obtain ⟨⟨a,b⟩,eq⟩ := (S.multiplicationEquiv ns).surjective i
      have pair := S.multiplicationRepIso ns a b
      change S.multiplicationLabel ns (a,b) = i at eq
      rw [eq] at pair
      have natdim (X : C) [Simple X] : ∃ t : ℕ, fusionFPDim ℂ X = t := by
        obtain ⟨z,h⟩ := integral X
        have xpos : 0 < fusionFPDim ℂ X := (fusionFPDim_iso ℂ (SimpleClass.repOfIso X)) ▸ fusionFPDim_rep_pos ℂ (SimpleClass.of X)
        have pos : 0 < z := by exact_mod_cast (h ▸ xpos)
        exact ⟨z.toNat,h.trans (by exact_mod_cast (Int.toNat_of_nonneg pos.le).symm)⟩
      let := S.simple_underlying a.rep
      let := S.centralizer.simple_underlying b.rep
      obtain ⟨m,hm⟩ := natdim a.rep.obj
      obtain ⟨l,hl⟩ := natdim b.rep.obj
      have prod : m * l = p^e := by
        have eq := fusionFPDim_iso ℂ pair
        rw [fusionFPDim_tensor,hm,hl,hi] at eq
        exact_mod_cast eq.symm
      have descend (T : ClosedSimpleClasses ℂ C) (properT : T < ⊤) (ndT : IsMugerNondegenerate T.Category)
          (x : SimpleClass T.Category) {f : ℕ} (nz : 0 < f) (dx : fusionFPDim ℂ x.rep.obj = (p^f : ℕ)) :
          ∃ j : SimpleClass C, j ≠ fusionUnitClass ℂ ∧ Centralizes j.rep j.rep := by
        let := BraidedFusionCategory.ofExisting ℂ T.Category
        let := SimpleClass.fintype ℂ T.Category
        have intT : IsIntegralFusion (C := T.Category) ℂ := by
          intro X
          rw [T.fpDim_obj]
          exact integral X.obj
        obtain ⟨j,nu,hc⟩ := ih _ ((T.rank_lt_of_lt_top properT).trans_eq rank) rfl ndT intT x nz ((T.fpDim_obj _).trans dx)
        exact lift_self_centralizing T j nu hc
      obtain ⟨m',_,em⟩ := (Nat.dvd_prime_pow hp).mp (prod ▸ dvd_mul_right m l)
      obtain ⟨l',_,el⟩ := (Nat.dvd_prime_pow hp).mp (prod ▸ dvd_mul_left l m)
      by_cases z : m' = 0
      · have nz : 0 < l' := by
          by_contra! ll
          have : p^e = 1 := by simpa [em,el,z,Nat.eq_zero_of_le_zero ll] using prod.symm
          exact (ne_of_gt (one_lt_pow₀ hp.one_lt he.ne')) this
        exact descend S.centralizer cp ((S.nondegenerate_centralizer_iff ns).mpr nd) b nz
          (hl.trans (by exact_mod_cast el))
      · exact descend S proper ns a (Nat.pos_of_ne_zero z) (hm.trans (by exact_mod_cast em))
    · exact exists_simple_of_degenerate_subcategory S ns

/-- A nontrivial simple with trivial self-monodromy in the prime-power
case. Such a simple generates the symmetric subcategory of EGNO 9.15.2. -/
theorem exists_self_centralizing_of_prime_power_simple
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) ℂ)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (i : SimpleClass C) (hi : fusionFPDim ℂ i.rep = (p^e : ℕ)) :
    ∃ j : SimpleClass C, j ≠ fusionUnitClass ℂ ∧ Centralizes j.rep j.rep := by
  let := SimpleClass.fintype ℂ C
  exact primePower_self_centralizing _ p hp rfl nd integral i he hi

/-- EGNO 9.15.2. A noninvertible simple of prime-power FP dimension
in an integral nondegenerate braided fusion category forces a nontrivial
symmetric fusion subcategory. -/
theorem exists_symmetric_of_prime_power_simple {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (integral : IsIntegralFusion (C := C) ℂ)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (i : SimpleClass C) (hi : fusionFPDim ℂ i.rep = (p^e : ℕ)) :
    ∃ S : ClosedSimpleClasses ℂ C, ClosedSimpleClasses.trivial ℂ < S ∧ S ≤ S.centralizer := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨j,nu,central⟩ := exists_self_centralizing_of_prime_power_simple nd integral hp he i hi
  exact exists_symmetric_of_centralizes_self j nu central

end CatLib
