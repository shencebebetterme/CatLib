/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:40:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InductionLink
public import CatLib.FusionCategory.Frobenius.ComponentNorm

/-! # The common factor of an arbitrary restricted component

Proposition 10.3 of Burciu–Palcoux v3, in the projected algebra model
of induction. The mass is summed on the original module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Linking.Induction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter BlockMorita
open TwoCategory TwoCategory.ModCat LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {E : ClosedSimpleClasses ℂ C} {N : Modules C} {J : N} [Simple J] {H : C}
    (R : Induction E N J H) (a : ModuleInternalHom C J J H)

abbrev regularObject : modulesOver R.B := RightModules.regular R.B.X

def factor : ℂ := squared R.link.v R.link.w R.F.obj

/-- Every lift lives in the E-component of the regular module. Its norm
is computed there by the restricted adjunctions. -/
def Lift (K : N) (L : modulesOver R.B) : Prop :=
  Simple L ∧ InComponent E R.regularObject L ∧
  Nonempty (R.G.obj.toFunctor.obj L ≅ K) ∧
  R.link.src.RestrictedTrace E L (R.link.src.squaredNorm L) ∧
  R.link.tgt.squaredNorm K / R.link.src.squaredNorm L = R.factor

omit [Simple J] in
theorem lift_end (L : modulesOver R.B) [Simple L] {T : C}
    (b : ModuleInternalHom C L L T) (hl : InComponent E R.regularObject L) :
    E.property T := by
  let := R.reg
  let := R.link.src.baseMonoidal
  let := R.link.src.baseLinear
  let := SimpleClass.fintype ℂ (Block R.link.u R.link.u)
  obtain ⟨T,ht,_⟩ := Local.transport_projection E R.link.src.base R.B.X
  have mem := E.isTensor.of_iso R.projected.symm (E.supportedPart H).supported
  exact R.link.src.contains_end E T ht (Local.regularEndWitness R.B.X) b mem hl

include a in
theorem lift_simple (K : N) [Simple K] (hk : InComponent E J K) :
    ∃ L, R.Lift K L := by
  let := SimpleClass.fintype ℂ (Block R.link.u R.link.u)
  obtain ⟨T,ht,⟨p⟩⟩ := R.diagonal a
  let := R.link.tgt.image_simple K
  let := simple_underlying R.link.v R.link.w R.F
  have h := (R.link.tgt.component_iff E T ht J K).mpr hk
  obtain ⟨Z,hz,ho,⟨e⟩⟩ := orbit_lift R.F T R.X R.Y R.product p h
  have hs : LocalTrace.underlying T ≤ block R.link.u R.link.u := fun _ h => h.choose
  let Y : Block R.link.u R.link.v := ⟨Z,LocalTrace.orbit_supported hs R.X.property _ ho⟩
  let L := R.link.src.objects.inverse.obj Y
  let r : R.link.src.image L ≅ Z :=
    (block R.link.u R.link.v).ι.mapIso (R.link.src.objects.counitIso.app Y)
  let : Simple Y := LocalBlock.simple _ _ Y
  let : Simple L := simple_obj R.link.src.objects.inverse Y
  have ht' (W : C) : T.property (R.link.src.base.functor.obj W) ↔ E.property W := by
    rw [R.link.base_eq]
    exact ht W
  have hl : InComponent E R.regularObject L :=
    (R.link.src.component_iff E T ht' _ L).mp
      ((LocalTrace.orbit (LocalTrace.underlying T) R.X.obj).prop_of_retract (Retract.ofIso r) ho)
  let f := e ≪≫ whiskerRightIso r.symm R.F.obj
  let b := ModuleInternalHom.fusionWitness (C := C) ℂ L L
  have trace := R.link.src.restrictedTrace_of_end E L b (R.lift_end L b hl)
  refine ⟨L,inferInstance,hl,?_,trace,?_⟩
  · exact ⟨R.link.tgt.objects.fullyFaithfulFunctor.preimageIso
      ((block R.link.u R.link.w).isoMk (R.link.value R.G L ≪≫ f.symm))⟩
  let := R.link.src.image_simple L
  have t := squared_product _ _ _ (R.link.src.image_block L) R.F.property f
  exact (div_eq_iff (squared_ne_zero _ _ (R.link.src.image_block L))).mpr
    (t.trans (mul_comm _ _))

include a R in
/-- Containment of the internal end is constant on the whole component. -/
theorem contains_iff (K : N) [Simple K] {H' : C} (b : ModuleInternalHom C K K H')
    (hk : InComponent E J K) : E.property H ↔ E.property H' := by
  let := SimpleClass.fintype ℂ (Block R.link.u R.link.u)
  obtain ⟨T,ht,_⟩ := R.diagonal a
  exact ⟨fun h => R.link.tgt.contains_end E T ht a b h hk,
    fun h => R.link.tgt.contains_end E T ht b a h (inComponent_symm E N.semisimple J K hk)⟩

include a in
/-- Equation (10.5), including integrality and divisibility. -/
theorem proposition10_3 [Fintype (SimpleClass N.carrier)] :
    Simple R.G ∧
    R.link.tgt.componentMass E J / E.categoricalDim = R.factor ∧
    R.factor ≠ 0 ∧ IsIntegral ℤ R.factor ∧
    ∀ K : N, [Simple K] → InComponent E J K →
      IsIntegral ℤ (R.link.tgt.squaredNorm K / R.factor) ∧ ∃ L, R.Lift K L := by
  let := SimpleClass.fintype ℂ (Block R.link.u R.link.u)
  obtain ⟨T,ht,⟨p⟩⟩ := R.diagonal a
  obtain ⟨_,mass,nz,int,dvd⟩ := proposition10_3_linking T R.X R.F R.Y R.product p
  have eq : T.categoricalDim = E.categoricalDim := by
    rw [← restricted_diagonal R.link.u T, R.link.tgt.underlying_eq E T ht,
      R.link.tgt.diagonal_mass E]
  refine ⟨R.simple_functor,?_,nz,int,?_⟩
  · rw [R.link.tgt.componentMass_eq E T ht, ← eq]
    exact mass
  intro K _ hk
  let := R.link.tgt.image_simple K
  exact ⟨(dvd _ ((R.link.tgt.component_iff E T ht J K).mpr hk)).1, R.lift_simple a K hk⟩

open External

include a in
/-- The numerical identity in (10.6) uses only (10.5). -/
theorem equation10_6 [Fintype (SimpleClass N.carrier)] {K : N} [Simple K]
    {L : modulesOver R.B} (h : R.Lift K L) :
    E.categoricalDim * R.link.tgt.componentMass E J / R.link.tgt.squaredNorm K =
      E.categoricalDim ^ 2 / R.link.src.squaredNorm L := by
  obtain ⟨_,mass,nz,_⟩ := R.proposition10_3 a
  obtain ⟨s,_,_,_,ratio⟩ := h
  have ne : E.categoricalDim ≠ 0 := by
    let := E.fusionCategory
    let := SimpleClass.fintype ℂ E.Category
    rw [E.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
    exact categoricalDimOfIso_ne_zero ℂ _
  have sl := R.link.src.squaredNorm_ne_zero L
  rw [(div_eq_iff ne).mp mass, (div_eq_iff sl).mp ratio]
  field_simp

include a in
/-- Divisibility in (10.6), using precisely the geometric inputs of
the general divisibility theorem. -/
theorem equation10_6_integral [Fintype (SimpleClass N.carrier)]
    (eg : EsnaultGroechenig) (pure : PureBraids) (sec : OrderedForms) (inj : OrderedBoundary)
    (K : N) [Simple K] (hk : InComponent E J K) :
    IsIntegral ℤ (E.categoricalDim * R.link.tgt.componentMass E J / R.link.tgt.squaredNorm K) := by
  obtain ⟨L,h⟩ := R.lift_simple a K hk
  rw [R.equation10_6 a h]
  obtain ⟨s,hl,_⟩ := h
  let b := ModuleInternalHom.fusionWitness (C := C) ℂ L L
  exact R.link.src.local_divides E (Palcoux.divisibility_of_references eg pure sec inj) b
    (R.lift_end L b hl)

end CatLib.Frobenius.Linking.Induction

namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open TwoCategory Linking LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {C M : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]

/-- Proposition 10.3 and Corollary 10.4 on the same induced functor.
The module category is arbitrary. Both the projected algebra and
the simultaneous linking category are constructed in the proof. -/
theorem proposition10_3 (E : ClosedSimpleClasses ℂ C)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) (J : M) [Simple J] :
    let N := ModCat.of ℂ C M ss
    let H := fun K : M => ModuleInternalHom.fusionObject (C := C) ℂ K K
    ∃ R : Induction E N J (H J),
      Simple R.G ∧
      R.link.tgt.componentMass E J / E.categoricalDim = R.factor ∧
      R.factor ≠ 0 ∧ IsIntegral ℤ R.factor ∧
      (∀ K : M, [Simple K] → InComponent E J K →
        IsIntegral ℤ (R.link.tgt.squaredNorm K / R.factor) ∧
        (∃ L, R.Lift K L) ∧ (R.IsEquivalence ↔ E.property (H K))) ∧
      ∀ d : M → ℝ, IsModuleFPDimension (C := C) ℂ d →
        mass d = fusionGlobalFPDim (C := C) ℂ →
        let q := normalizedMass E ss d J
        q = fusionFPDim ℂ (H J) / fusionFPDim ℂ (E.supportedPart (H J)).obj ∧
        q = fusionFPDim ℂ (homObj R.F R.F) ∧ IsIntegral ℤ q ∧
        (q = 1 ↔ E.property (H J)) ∧ (¬ E.property (H J) → 2 ≤ q) ∧
        (q = 2 ↔ unitPlusInvolution (homObj R.F R.F)) ∧ (R.IsEquivalence ↔ E.property (H J)) := by
  let N := ModCat.of ℂ C M ss
  let : Nonempty (SimpleClass M) := ⟨SimpleClass.of J⟩
  let : SimpleObject N := Linking.simple irr ss
  let a := fun X Y : M => ModuleInternalHom.fusionWitness (C := C) ℂ X Y
  obtain ⟨R⟩ := Induction.exists_induction (N := N) (J := J) E (a J)
  obtain ⟨s,h,nz,int,hk⟩ := R.proposition10_3 (a J J)
  refine ⟨R,s,h,nz,int,?_,fun d hd nd => R.corollary10_4 (a J J) irr d hd nd⟩
  intro K _ k
  obtain ⟨d,⟨hd,nd⟩,_⟩ := existsUnique_moduleFPDimension ℂ irr ss
  obtain ⟨_,_,_,_,_,_,eq⟩ := R.corollary10_4 (a J J) irr d hd nd
  exact ⟨(hk K k).1,(hk K k).2,eq.trans (R.contains_iff (a J J) K (a K K) k)⟩

end CatLib.Frobenius.Local
