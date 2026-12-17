/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:38:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTracePresentation
public import CatLib.FusionCategory.Frobenius.LocalTraceRegular
public import CatLib.FusionCategory.Frobenius.LocalTraceRestriction
public import CatLib.FusionCategory.Frobenius.LocalProjection

/-! # Local categorical divisibility from the §9 construction

Burciu–Palcoux 2612.01644v2, Theorem 1.4, Corollary 10.2 and (1.2).
The inputs are the ordinary global divisibility theorem and a §9
linking presentation with graded corner for the restricted tensor
adjunctions. Restriction, trace comparison and the square root are proved here.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open scoped CatLib.SerreSubcategory Classical
attribute [local instance] blockFusion ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable (global : ∀ (T : Type 1) [Category.{0} T] [FusionCategory ℂ T], Divisibility T)
    {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

section Block

variable (D : ClosedSimpleClasses ℂ (Block u u))

/-- The objects of D viewed in the ambient multifusion category. -/
def underlying : ObjectProperty A := fun X => ∃ h : block u u X, D.property ⟨X, h⟩

instance : (underlying D).IsStableUnderRetracts where
  of_retract {X Y} r h := by
    obtain ⟨hy, d⟩ := h
    let hx := block_of_retract u u r hy
    let t : Retract (⟨X, hx⟩ : Block u u) ⟨Y, hy⟩ :=
      ⟨(block u u).homMk r.i, (block u u).homMk r.r, (block u u).hom_ext r.retract⟩
    let : Mono t.i := ⟨fun _ _ e => by
      simpa only [Category.assoc, t.retract, Category.comp_id] using e =≫ t.r⟩
    exact ⟨hx, D.property.prop_of_mono t.i d⟩

variable [Fintype (SimpleClass (Block u u))]

instance : ObjectProperty.TensorLE (underlying D) (underlying D) (underlying D) where
  prop_tensor X Y hx hy := by
    obtain ⟨bx, dx⟩ := hx
    obtain ⟨by', dy⟩ := hy
    exact ⟨tensor_mem_block u u bx.1 by'.2,
      ObjectProperty.prop_tensor (Q := D.property) dx dy⟩

variable {J : A} [Simple J] (hj : block u v J)

/-- The internal end JJ* in the diagonal block. -/
def blockEnd (hj : block u v J) : Block u u :=
  ⟨J ⊗ (Jᘁ : A), tensor_mem_block u u hj.1 (dual_column hj.1)⟩

omit [Simple V] [Fintype (SimpleClass (Block u u))] in
theorem underlying_end (h : D.property (blockEnd hj)) :
    underlying D (J ⊗ (Jᘁ : A)) := ⟨(blockEnd hj).property, h⟩

include global in
/-- Categorical part of Theorem 1.4. No separation of the endpoints
or pseudo-unitarity hypothesis is needed. -/
theorem theorem1_4 (h : D.property (blockEnd hj)) (s : J ≅ (doubleDual A).obj J)
    (corner : OrbitCorner D.Category (underlying_end D hj h) s)
    (t : ∀ i : SimpleClass D.Category, i.rep ≅ (doubleDual D.Category).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / blockNormOfIso ℂ u v s) := by
  have hu : underlying D U := ⟨(𝟙_ (Block u u)).property, D.property.prop_unit⟩
  exact categorical_of_orbit global hu (fun _ h => h.choose) hj corner t

end Block

section Module
variable {C M : Type*} [Category* C] [Category* M] [FusionCategory ℂ C]
    [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [FiniteAbelianCategory ℂ M] [Fintype (SimpleClass C)]
    (L : ModuleLink C M u v) {J : M} [Simple J] {H : C}

include global in
/-- Categorical part of Corollary 10.2. The acting category is generated
by the actual representing object of the internal end in C. -/
theorem corollary10_2 (a : ModuleInternalHom C J J H)
    (s : L.image J ≅ (doubleDual A).obj (L.image J))
    (corner : OrbitCorner (Local.generated H).Category
      (diagonal_end L a (Local.mem_generated H)) s)
    (t : ∀ i : SimpleClass (Local.generated H).Category, i.rep ≅ (doubleDual _).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / L.squaredNorm J) := by
  let := L.image_simple J
  rw [L.squaredNorm_eq J s]
  exact categorical_of_orbit global (diagonal_unit L (Local.generated H).property)
    (diagonal_supported L _) (L.image_block J) corner t

end Module

section Regular
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (D : ClosedSimpleClasses ℂ C)

instance : D.property.IsStableUnderRetracts where
  of_retract r h := D.property.prop_of_mono r.i h

variable [Fintype (SimpleClass C)] {X : C} [Simple X]

include global in
/-- Local divisibility for an arbitrary ordinary fusion subcategory
containing XX*. -/
theorem regular (h : D.property (X ⊗ (Xᘁ : C))) (s : X ≅ (doubleDual C).obj X)
    (corner : OrbitCorner D.Category h s)
    (t : ∀ i : SimpleClass D.Category, i.rep ≅ (doubleDual D.Category).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / squaredNormOfIso ℂ s) := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  have hx : orbit D.property X X :=
    ⟨𝟙_ C, D.property.prop_unit, ⟨Retract.ofIso (λ_ X).symm⟩⟩
  let a := HasRightDual.exact (X := X)
  let b := reversePairing s
  rw [← pairingNorm_reverse ℂ s]
  exact PairedCorner.divides corner global (sub_id_ne_zero D.property.prop_unit)
    (sub_id_ne_zero hx) (regularTrace _ _ a b) (regularTrace _ _ b a) t

include global in
/-- Formula (1.2) with the positive real square root. -/
theorem equation1_2 (s : X ≅ (doubleDual C).obj X)
    (corner : OrbitCorner (Local.generated (X ⊗ (Xᘁ : C))).Category
      (Local.mem_generated (X ⊗ (Xᘁ : C))) s)
    (t : ∀ i : SimpleClass (Local.generated (X ⊗ (Xᘁ : C))).Category,
      i.rep ≅ (doubleDual _).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t / (Real.sqrt (squaredNormOfIso ℂ s).re : ℂ)) := by
  have sq := regular global _ (Local.mem_generated _) s corner t
  let z := simpleDoubleDualIso (C := C) ℂ
  obtain ⟨r, hr, eq⟩ := squaredNormOfIso_positive z (SimpleClass.of X)
  have hv := (squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) _ s).symm.trans eq
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [div_pow, hv, Complex.ofReal_re, ← Complex.ofReal_pow, Real.sq_sqrt hr.le, ← hv]
  exact sq

end Regular
end CatLib.Frobenius.LocalTrace
