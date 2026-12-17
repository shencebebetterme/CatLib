/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:39:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalOrbitSummands
public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedSymmetry
public import CatLib.FusionCategory.Frobenius.LinkingMass
public import CatLib.FusionCategory.Frobenius.ParityRestriction

/-! # Categorical masses and internal ends of restricted components -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter BlockMorita LocalBlock
open scoped Classical MonoidalLeftAction CatLib.Frobenius.LocalBlock CatLib.SerreSubcategory
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {C M A : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

namespace LocalBlock

/-- If the generator has supported end then so does each of its
translates and each of their summands. -/
theorem orbit_end (T : ClosedSimpleClasses ℂ (Block u u)) (X Y : Block u v) [Simple X]
    (mem : T.property (homObj X X))
    (hy : LocalTrace.orbit (LocalTrace.underlying T) X.obj Y.obj) :
    T.property (homObj Y Y) := by
  let := SimpleClass.fintype ℂ (Block u u)
  have h := (translate_mem_iff X T mem Y).mp hy
  have r : LocalTrace.underlying T (X.obj ⊗ Y.objᘁ) :=
    ⟨(homObj Y X).property,T.isTensor.of_iso (homObjDual X Y) (T.isTensor.dual h).2⟩
  exact (LocalTrace.back r Y.obj hy).choose_spec

end LocalBlock

variable (E : ClosedSimpleClasses ℂ C)

/-- Membership of K in the E-component of J. -/
def InComponent (J K : M) : Prop :=
  ∃ Z : C, E.property Z ∧ Nonempty (Retract K (Z ⊙ₗ J))

variable [Fintype (SimpleClass C)]

theorem inComponent_symm [LinearModuleCategory C M ℂ] (ss : ∀ X : M, IsFiniteSemisimple X)
    (J K : M) [Simple J] [Simple K] (h : InComponent E J K) : InComponent E K J := by
  let := RestrictAction.action E.property.ι M
  let := Local.restriction_linear (M := M) E
  have iff (X Y : M) [Simple X] : InComponent E X Y ↔ Local.orbit E.Category X Y := by
    rw [Local.orbit_iff_retract E.Category ss X]
    exact ⟨fun ⟨R,r,h⟩ => ⟨⟨R,r⟩,h⟩,fun ⟨R,h⟩ => ⟨R.obj,R.property,h⟩⟩
  have r : ActionReachable E.Category (SimpleClass.of J) (SimpleClass.of K) :=
    (simpleSupportIn_rep_iff _ _).mp ((Local.orbit E.Category J).prop_of_iso
      (SimpleClass.repOfIso _).symm ((iff J K).mp h))
  have ex : IsExactModuleAction E.Category M := fun _ _ _ => projective_of_semisimple ss _
  exact (iff K J).mpr ((Local.orbit E.Category K).prop_of_iso (SimpleClass.repOfIso _)
    ((simpleSupportIn_rep_iff _ _).mpr (r.symm ℂ ex)))

namespace ModuleLink

variable (L : ModuleLink C M u v) (T : ClosedSimpleClasses ℂ (Block u u))
    (ht : ∀ Z, T.property (L.base.functor.obj Z) ↔ E.property Z)

include ht in
omit [Simple V] [Fintype (SimpleClass C)] in
theorem underlying_eq :
    LocalTrace.underlying T = LocalTrace.diagonal L E.property := by
  let := SimpleClass.fintype ℂ (Block u u)
  funext Y
  apply propext
  constructor
  · rintro ⟨p,h⟩
    let R : Block u u := ⟨Y,p⟩
    let e := L.base.counitIso.app R
    have h' := (ht _).mp (T.isTensor.of_iso e.symm h)
    exact ⟨_,h',⟨Retract.ofIso ((block u u).ι.mapIso e.symm)⟩⟩
  rintro ⟨X,h,⟨r⟩⟩
  exact (LocalTrace.underlying T).prop_of_retract r ⟨(L.base.functor.obj X).property,(ht _).mpr h⟩

include ht in
omit [Simple V] [Fintype (SimpleClass C)] in
theorem component_iff (J K : M) :
    LocalTrace.orbit (LocalTrace.underlying T) (L.image J) (L.image K) ↔ InComponent E J K := by
  rw [L.underlying_eq E T ht]
  exact LocalTrace.image_orbit_iff L E.property J K

/-- The numerator of (10.5) on the actual simple classes of N. -/
def componentMass [Fintype (SimpleClass M)] (J : M) :=
  ∑ i : SimpleClass M, if InComponent E J i.rep then L.squaredNorm i.rep else 0

include ht in
omit [Fintype (SimpleClass C)] in
theorem componentMass_eq [Fintype (SimpleClass M)] (J : M) :
    L.componentMass E J =
      restrictedDimension u v (LocalTrace.orbit (LocalTrace.underlying T) (L.image J)) := by
  let := LocalBlock.finite u v
  let := SimpleClass.fintype ℂ (Block u v)
  let q := SimpleClass.equivOfEquivalence L.objects
  let t (i : SimpleClass (Block u v)) : i.rep.obj ≅ (doubleDual A).obj i.rep.obj :=
    (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some
  let P := LocalTrace.orbit (LocalTrace.underlying T) (L.image J)
  rw [restricted_sum u v _ (LocalTrace.orbit_supported (fun _ h => h.choose) (L.image_block J)) t]
  refine Fintype.sum_equiv q _ _ fun i => ?_
  let e : (q i).rep ≅ L.objects.functor.obj i.rep := SimpleClass.mapRepIso L.objects.functor i
  let r : (q i).rep.obj ≅ L.image i.rep := (block u v).ι.mapIso e
  let := simple_underlying u v (q i).rep
  exact if_congr ((L.component_iff E T ht J i.rep).symm.trans (iff_of_iso P r).symm)
    (norm_iso u v r (t _) _).symm rfl

variable [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ]

include ht in
omit [Fintype (SimpleClass C)] in
theorem contains_end {J K : M} [Simple J] [Simple K] {H H' : C}
    (a : ModuleInternalHom C J J H) (b : ModuleInternalHom C K K H')
    (mem : E.property H) (hk : InComponent E J K) : E.property H' := by
  let := SimpleClass.fintype ℂ (Block u u)
  let X := L.objects.functor.obj J
  let Y := L.objects.functor.obj K
  let := simple_obj L.objects.functor J
  let f : L.base.functor.obj H ≅ homObj X X := (block u u).isoMk (LocalTrace.internalHomIso L a)
  let g : L.base.functor.obj H' ≅ homObj Y Y := (block u u).isoMk (LocalTrace.internalHomIso L b)
  exact (ht H').mp (T.isTensor.of_iso g.symm
    (orbit_end T X Y (T.isTensor.of_iso f ((ht H).mpr mem)) ((L.component_iff E T ht J K).mpr hk)))

/-- Realize the norm by the two scalar composites of the restricted
adjunctions. The products and morphisms are taken inside the E-orbit. -/
def RestrictedTrace (K : M) (z : ℂ) : Prop :=
  let P := LocalTrace.diagonal L E.property
  let Q := LocalTrace.orbit P (L.image K)
  ∃ h : P (L.image K ⊗ (L.image K)ᘁ),
    let F := LocalTrace.tensor (LocalTrace.forward P (L.image K))
    let G := LocalTrace.tensor (LocalTrace.back h)
    ∃ (d : F ⊣ G) (e : G ⊣ F) (l r : ℂ),
      d.unit ≫ e.counit = l • 𝟙 (𝟭 P.FullSubcategory) ∧
      e.unit ≫ d.counit = r • 𝟙 (𝟭 Q.FullSubcategory) ∧ l * r = z

theorem restrictedTrace_of_end (K : M) [Simple K] {H : C}
    (a : ModuleInternalHom C K K H) (h : E.property H) :
    L.RestrictedTrace E K (L.squaredNorm K) :=
  ⟨LocalTrace.diagonal_end L a h, LocalTrace.trace_module L a h⟩

end ModuleLink
end CatLib.Frobenius
