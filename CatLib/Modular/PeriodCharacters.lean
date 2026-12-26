/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:39:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonTrace
public import CatLib.FusionCategory.Indicators.GaloisTrace
public import CatLib.CategoryTheory.Monoidal.Centralizer.Period
public import CatLib.Modular.DatumOfRibbon

/-! # Cyclotomic values of Hopf-link characters from a braiding period -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidingPeriod
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (E : IntermediateField ℚ k)
    {n : ℕ} [NeZero n] {ζ : k} (prim : IsPrimitiveRoot ζ n) (hz : ζ ∈ E)
    (period : Holds C n 1) (dim : ∀ i : SimpleClass C, ribbonTrace k r i.rep (𝟙 _) ∈ E)

include prim hz period dim in
theorem sMatrix_mem_of_period (i j : SimpleClass C) : r.sMatrix k i j ∈ E := by
  let f := doubleBraiding i.rep j.rep
  let a := End.of f.hom
  let b := End.of f.inv
  have ab : a * b = 1 := congrArg End.of f.inv_hom_id
  have ba : b * a = 1 := congrArg End.of f.hom_inv_id
  have hb : b ^ n = 1 := sub_eq_zero.mp ((pow_one _).symm.trans (period i.rep j.rep))
  have ha : a ^ n = 1 := by
    have h := (show Commute a b from ab.trans ba.symm).mul_pow n
    rwa [ab, hb, one_pow, mul_one, eq_comm] at h
  rw [r.sMatrix_apply k i j]
  change ribbonTrace k r _ a.asHom ∈ E
  rw [ribbonTrace_eq_sum_multiplicity_trace]
  refine E.sum_mem fun l _ => E.mul_mem (dim l) ?_
  have h : Linear.rightComp k l.rep a.asHom ^ n = 1 := by
    rw [← Frobenius.rightComp_pow, ha]
    exact LinearMap.ext fun g => Category.comp_id g
  obtain ⟨z, hroot, htrace⟩ := finite_order_trace_spectrum _ h
  rw [show LinearMap.trace k _ (Linear.rightComp k l.rep a.asHom) = ∑ t, z t
    from by simpa using htrace 1]
  refine E.sum_mem fun t _ => ?_
  obtain ⟨m, _, e⟩ := prim.eq_pow_of_pow_eq_one (hroot t)
  exact e ▸ pow_mem hz m

include prim hz period dim in
theorem characters_of_period (hm : r.IsModular k) :
    ∃ f : GrothendieckRing C →+* (SimpleClass C → E), Function.Injective f ∧
      ∀ x i, (f x i : k) = normalizedRowMap k r x i := by
  have mem (x : GrothendieckRing C) (j : SimpleClass C) : normalizedRowMap k r x j ∈ E := by
    let b := simpleBasis (C := C) k
    change hopfLinkCharacterOver k r j x ∈ E
    rw [← b.sum_repr x, map_sum]
    refine E.sum_mem fun i _ => ?_
    rw [map_zsmul, show b i = _ from simpleBasis_apply k i]
    apply E.zsmul_mem
    change normalizedRowMap k r _ j ∈ E
    rw [normalizedRowMap_simple]
    exact E.div_mem (sMatrix_mem_of_period k r E prim hz period dim _ _)
      (sMatrix_mem_of_period k r E prim hz period dim _ _)
  let f : GrothendieckRing C →+* (SimpleClass C → E) :=
    { toFun := fun x j => ⟨_, mem x j⟩
      map_one' := by ext j; exact congrFun (map_one (normalizedRowMap k r)) j
      map_zero' := by ext j; exact congrFun (map_zero (normalizedRowMap k r)) j
      map_add' := fun x y => by ext j; exact congrFun (map_add (normalizedRowMap k r) x y) j
      map_mul' := fun x y => by ext j; exact congrFun (map_mul (normalizedRowMap k r) x y) j }
  refine ⟨f, fun x y h => normalizedRowMap_injective k r hm ?_, fun _ _ => rfl⟩
  exact funext fun j => congrArg Subtype.val (congrFun h j)

end CatLib.FusionCenter
