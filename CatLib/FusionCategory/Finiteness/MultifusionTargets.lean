/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:31:19 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ActionMultiplicityBound
public import CatLib.FusionCategory.Finiteness.TensorFunctors
public import CatLib.FusionCategory.RestrictedRegularAction
public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Restriction matrices of tensor functors between multifusion categories

Regard the target as a module over the source. The action on simple objects is
uniformly bounded. Applying it to the simple summands of the tensor unit bounds
the ordinary restriction matrix without requiring either unit to be simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Module
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
section
variable [MultifusionCategory k C] [MultifusionCategory k D]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass D
local notation "B" => GrothendieckRing.semisimpleBasedRingData k (IsMultifusionCategory.semisimple (C := C) k)

/-- A uniform bound on entries of all restriction matrices, expressed in
terms of the source fusion rules and the multiplicities in the target unit. -/
theorem multifusion_tensorFunctorMultiplicity_le [Fintype I] [Fintype L]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] (i : I) (t : L) :
    finrank k (t.rep ⟶ F.obj i.rep) ≤ ∑ s : L, finrank k (s.rep ⟶ 𝟙_ D) *
      PositiveModuleBasis.tableBound (B).toPositiveBasis := by
  let := RestrictAction.action F D
  let := tensorFunctor_restrictedRegularLinear k F
  let ss := IsMultifusionCategory.semisimple (C := D) k
  rw [← (Linear.homCongr k (Iso.refl t.rep) (ρ_ (F.obj i.rep))).finrank_eq]
  change finrank k (t.rep ⟶ (tensorLeft (F.obj i.rep)).obj (𝟙_ D)) ≤ _
  rw [(ss (𝟙_ D)).finrank_map_sum k (tensorLeft (F.obj i.rep)) t.rep]
  exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (moduleActionMultiplicity_le k C ss i s t)

/-- There are only finitely many underlying functors up to isomorphism in
any family of tensor functors between fixed multifusion categories. -/
theorem finite_underlying_multifusion_tensorFunctors {J : Type*} (F : J → C ⥤ D)
    [∀ j, (F j).Additive] [∀ j, (F j).Monoidal] [∀ j, (F j).Linear k] :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, Nonempty (F j ≅ F i) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite L
  let n := ∑ s : L, finrank k (s.rep ⟶ 𝟙_ D) * PositiveModuleBasis.tableBound (B).toPositiveBasis
  let table (j : J) (i : I) (t : L) : Fin (n+1) :=
    ⟨_,Nat.lt_succ_of_le (multifusion_tensorFunctorMultiplicity_le k (F j) i t)⟩
  let T := Set.range table
  let := Fintype.ofFinite T
  choose rep eq using fun x : T => x.property
  refine ⟨Finset.univ.image rep,fun j => ?_⟩
  let x : T := ⟨table j,j,rfl⟩
  refine ⟨rep x,Finset.mem_image_of_mem _ (Finset.mem_univ x),⟨?_⟩⟩
  let ss := IsMultifusionCategory.semisimple (C := D) k
  exact Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple k) _ _ fun i =>
      IsFiniteSemisimple.isoOfHomDimensions k (ss _) (ss _) fun t =>
        (congrArg Fin.val (congrFun (congrFun (eq x) i) t)).symm
end

/-- EGNO 9.1.5 for an arbitrary multifusion source and target.
Both the underlying functor and its strong monoidal structure may vary. -/
theorem finite_tensorFunctors_to_multifusion [CharZero k] [MultifusionCategory k C]
    [MultifusionCategory k D] {J : Type*} (F : J → C ⥤ D)
    [∀ j, (F j).Additive] [∀ j, (F j).Monoidal] [∀ j, (F j).Linear k] :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ e : F j ≅ F i, e.hom.IsMonoidal :=
  finite_tensorFunctors_of_finite_underlying k F (finite_underlying_multifusion_tensorFunctors k F)

end CatLib
